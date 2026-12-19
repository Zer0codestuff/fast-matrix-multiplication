#!/usr/bin/env python3
"""Replay C5→AT47 local minimum/disjointness tensor identifications at radius ten."""
from pair49_shrink import *
from deep_removals_types_match import profile,relation_iso
from itertools import permutations
def read_types(center):
    return json.loads((H/f'deep_removals_types_{center}_n10_orbits.json').read_text())
def journals(file):
    if file.exists():
        for l in file.read_text().splitlines():
            try:yield json.loads(l)
            except json.JSONDecodeError:continue
def certify(x,y,p):
    T=x['terms'];U=y['terms'];P=x['rank_type'];Q=y['rank_type'];R=len(T);assert len(U)==R
    assert sorted(p)==list(range(R))
    def code(v):return sum(1<<p[j] for j in bits(v))
    X=[tuple(sorted(code(v) for v in m)) for m in x['relations']]
    for modes in permutations(range(3)):
      if any(tuple(y['relations'][modes[i]])!=X[i] for i in range(3)):continue
      routes=[]
      for i,m in enumerate(modes):
        B={}
        for j in range(R):
            a,b=T[j][i],U[p[j]][m]
            while a:
                z=a.bit_length()-1
                if z not in B:B[z]=(a,b);break
                u,v=B[z];a^=u;b^=v
            if not a:assert not b
        assert len(B)==P[i]==Q[m] and len(system_cols(v for u,v in B.values()))==Q[m]
        axis=[]
        for j in range(P[i]):
            a=1<<j;b=0
            while a:
                u,v=B[a.bit_length()-1];a^=u;b^=v
            axis.append(b)
        routes.append(axis)
      def push(row):
        out=[0]*3
        for i,k in enumerate(modes):out[k]=xor_words(routes[i][j] for j in bits(row[i]))
        return tuple(out)
      assert all(push(t)==tuple(U[p[j]]) for j,t in enumerate(T))
      assert xor_words(rank1(*push(t),Q) for t in T)==xor_words(rank1(*t,Q) for t in U)
      return modes,routes
    raise AssertionError('No mode permutation realizes computed relation isomorphism')
def main():
    F=read_types('C5');D=read_types('AT47');J={tuple(tuple(v) for v in d['relations']):i for i,d in enumerate(F)}
    C=json.loads((H/'deep_n10_C5_checkpoint.json').read_text())
    assert C['minima_unique_types']==len(F) and C['minima_unique_masks']==sum(len(d['masks']) for d in F)
    row=defaultdict(list);P=[profile(k,10) for k in J]
    for i,k in enumerate(J):row[P[i][0]].append((i,k))
    old={x['AT47']:x for x in journals(H/'deep_n10_cross_seed_isom.jsonl')}
    if len(old)<len(D):
      with (H/'deep_n10_cross_seed_isom.jsonl').open('a') as f:
        for i,d in enumerate(D):
          if i in old:continue
          k=tuple(tuple(v) for v in d['relations']);Q=profile(k,10);hit=None
          if k in J:hit=(J[k],list(range(10)))
          else:
            for j,u in row[Q[0]]:
              p=relation_iso(u,k,10,P[j],Q)
              if p is not None:hit=(j,p);break
          q={'AT47':i,'C5':None}
          if hit:
            j,p=hit;m,routes=certify(F[j],d,p);q.update(C5=j,term_permutation=p,mode_route=m,factor_routes=routes)
          print(json.dumps(q,separators=(',',':')),file=f,flush=True)
          old[i]=q
    hit={i:x['C5'] for i,x in old.items() if x['C5'] is not None}
    no=set()
    for x in journals(H/'deep_n10_C5_fano.jsonl'):
        if x['status']=='complete' and not x['local']:no.add(x['type'])
    for p in list(H.glob('rank47_local_exact_C5_n10_*.json')):
        d=json.loads(p.read_text())
        if d['result'] is False:no.add(d['type'])
    for i,j in hit.items():
        q=old[i];m,r=certify(F[j],D[i],q['term_permutation'])
        assert list(m)==list(q['mode_route']) and r==q['factor_routes']
    veto={i:j for i,j in hit.items() if j in no}
    nt=lambda L:sum(len(D[i]['masks']) for i in L)
    X={'known_unique':hit,'no_binary_disjoint':veto,'counts':{'unique_AT47_types':len(hit),'unique_AT47_masks':nt(hit),
                                                                  'no_binary_AT47_types':len(veto),'no_binary_AT47_masks':nt(veto)}}
    print(X['counts'],flush=True)
    (H/'deep_n10_AT47_cross_exact.json').write_text(json.dumps(X,separators=(',',':'))+chr(10))
if __name__=='__main__':main()
