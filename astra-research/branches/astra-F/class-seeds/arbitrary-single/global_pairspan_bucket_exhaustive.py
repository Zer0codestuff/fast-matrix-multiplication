#!/usr/bin/env python3
"""All 48-dyad bases extending the global frame by one enumerated rank-two-difference coset."""
from global_pairspan_bucket_candidates import *
from pairframe_orbits import mm,inv
from collections import defaultdict
def automorphisms():
    G=json.loads((H/'global_pairframe_switch_isotopies.json').read_text())
    out=[]
    for d,T in G['frames']['AT47']['orientations'].items():
        for P,Q,R,c,*s in T['maps']:
            I=inv(Q);J=inv(R)
            out.append((d,P,Q,I,J,s))
    return out
def main(): 
    F=json.loads((H/'global_pairspan_switches.json').read_text())[0];A,B,C=frame(F)
    base=json.loads((H/'global_pairspan_rank2_buckets.json').read_text())
    suffix=''
    if '--complete' in sys.argv:
        G=[g for q,g in json.loads((H/'global_pairspan_rank2_complete.json').read_text())['all_buckets']]
        suffix='_complete'
    elif '--new' in sys.argv:
        seedq={int(q) for q,g in base['all_buckets']}
        G=[g for q,g in json.loads((H/'global_pairspan_rank2_sparse_6.json').read_text())['all_buckets'] if int(q) not in seedq]
        suffix='_new'
    else:G=base['at_least_three']
    H0=automorphisms();terms=[tuple(sorted((a,b) for a,b,k in g)) for g in G];idx={t:i for i,t in enumerate(terms)}
    assert len(terms)==len(idx)
    def map_term(T,h):
        d,P,Q,I,J,s=h;a,b=T;x=mm(mm(P,a),I);y=mm(mm(Q,b),J)
        return (x,y) if d=='direct' else (trans(y),trans(x))
    totals=Counter();out=[];seen=set()
    for gi,g in enumerate(G):
        g=sorted(g)
        O=[idx[tuple(sorted(map_term(t,h) for t in terms[gi]))] for h in H0]
        if min(O)!=gi:continue
        totals['buckets']+=1
        L=[h for h,z in zip(H0,O) if z==gi]
        E0={tuple(t[:2]):i for i,t in enumerate(g)}
        M=[(tuple(E0[map_term(t[:2],h)] for t in g),h[-1]) for h in L]
        for w in range(2 if suffix else 3,len(g)+1):
          for I in combinations(range(len(g)),w):
            Z=[tuple(sorted(p[i] for i in I)) for p,s in M]
            if min(Z)!=I:continue
            R=[s for z,(p,s) in zip(Z,M) if z==I]
            totals['outside_subsets']+=1
            Y=[g[i] for i in I]
            if suffix=='_complete' and w==2:
                k=(Y[0][2]^Y[1][2]).bit_count()
                if min(k,48-k)<=2:
                    totals['pairs_covered_by_flip']+=1
                    continue
            for E in (False,True):
              classes=defaultdict(list)
              n0=w-1+int(E)
              for j in range(47):
                x=sum((((Y[r][2]^Y[0][2])>>j)&1)<<(r-1) for r in range(1,w))|((1<<(w-1)) if E else 0)
                if x:classes[x].append(j)
              for v in combinations(classes,n0):
                if len(system_cols(v))!=n0:continue
                for J in product(*(classes[j] for j in v)):
                  missing=tuple(sorted(J+(() if E else (47,))))
                  if any(tuple(sorted(s[i] for i in missing))<missing for s in R):continue
                  totals['basis']+=1
                  rows=[(1<<w)-1];rhs=[0]
                  for j in missing:
                    if j==47:continue
                    rows.append(sum((item[2]>>j&1)<<i for i,item in enumerate(Y))|((1<<w) if E else 0));rhs.append(C[j])
                  X=solve_system(rows,rhs,w+int(E));assert X is not None
                  T=[(a,b,c) for (a,b,k),c in zip(Y,X) if c]
                  for j in range(47):
                    if j in missing:continue
                    v=C[j]^(X[-1] if E else 0)^xor_words(X[i] for i,item in enumerate(Y) if item[2]>>j&1)
                    if v:T.append((A[j],B[j],v))
                  if E and X[-1]:T.append((A[47],B[47],X[-1]))
                  T=tuple(sorted(T))
                  assert T not in seen;seen.add(T);totals[f'length_{len(T)}']+=1
                  assert xor_words(rank1(*t,shape) for t in T)==goal
                  out.append(T)
    W={'attempts':totals['basis'],'counts':totals,'candidates':out}
    (H/f'global_pairspan_bucket_exhaustive{suffix}.json').write_text(json.dumps(W,separators=(',',':'))+'\n')
    print(dict(totals),flush=True)
if __name__=='__main__':main()
