"""Independent exact replay of all packet shift isomorphisms; identify remaining orbit reps."""
from pathlib import Path
from itertools import product
import argparse,json,collections,numpy as np
from flint import nmod_mat
from fmm_a308_packet19_quotient_rankone_dictionary import basis,red

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args();J=[json.load(open(f))for f in ['FMM-A322-native313-packet19-plus305-substitution-classes.json','FMM-A328-packet19-directional-shifts-297-w5.json','FMM-A328-packet19-directional-shifts-302-w5.json']+[f'FMM-A335-packet19-triple-directional-shifts-{i}-w{w}.json'for i,w in [(297,'0x1000'),(300,'0x1000'),(302,'0x1020'),(300,'0x1020')]]];ids=[(i,x['cls'])for i,X in enumerate(J)for x in X['classes']];P={u:u for u in ids};find=lambda u:u if P[u]==u else find(P[u]);S=[[q['compact_image_rows']for q in X['classes']]for X in J];N=[];group={}
 for l in a.source.read_text().splitlines():
    z=l.split()
    if z[0]=='rep':group[tuple(map(int,z[2:4]))]=int(z[1]);continue
    if z[0]!='iso':continue
    a0,b0,a1,b1,*q=map(int,z[1:]);Q=np.array([[q[0]>>(i*8+j)&1 for i in range(8)]for j in range(8)],dtype=np.int64);R=np.array([[t>>j&1 for t in q[1:]]for j in range(7)],dtype=np.int64);
    assert nmod_mat(R.tolist(),2).rank()==7 and nmod_mat(Q.tolist(),2).rank()==8
    S0=[int(w,16) for w in S[a0][b0]];S1=[int(w,16)for w in S[a1][b1]];A=basis(S1);assert len(A)==14
    for w in S0:
       M=np.array([[w>>(i*8+j)&1 for j in range(8)]for i in range(7)],dtype=np.int64);C=(R@M@Q.T)&1;b=sum(int(c)<<(i*8+j)for i,v in enumerate(C)for j,c in enumerate(v));assert red(A,b)==0
    P[find((a0,b0))]=find((a1,b1));N.append(dict(from_case=[a0,b0],to_case=[a1,b1],P=R.tolist(),Q=Q.tolist()))
 H=collections.defaultdict(list)
 for i in ids:H[find(i)].append(i)
 done={(i,0)for i in range(len(J))};C={}
 for f in Path('.').glob('FMM-A324-packet19-plus305-shift-*.log'):
    if any(w.startswith('DONE 1 1 1 ') for w in f.read_text().splitlines()):done.add((0,int(f.stem.split('-')[-1])))
 for f in [*Path('.').glob('FMM-A331-packet19-shift-orbit-?-???.log'),*Path('.').glob('FMM-A334-packet19-shift-orbit-?-???-fast.log'),*Path('.').glob('FMM-A338-packet19-shift-orbit-?-???-fast.log')]:
    if any(w.startswith('DONE 1 1 1 ') for w in f.read_text().splitlines()):
       q=f.stem.removesuffix('-fast').split('-');done.add((int(q[-2]),int(q[-1])))
 O=[];F=collections.Counter();
 for i,ls in sorted(H.items()):
    W=sorted({a for a,b in ls});F[tuple(W)]+=1;X=set(ls)&done
    O.append(dict(rep=i,orbit=ls,covered_families=W,verified_rank19_by=sorted(X),zero_span_rank=J[i[0]]['classes'][i[1]]['zero_span_rank']))
 print(dict(cases=len(ids),isomorphisms=len(N),orbits=len(H),families={str(k):x for k,x in F.items()},closed=sum(bool(x['verified_rank19_by'])for x in O)),flush=True)
 for x in O:print(dict(rep=x['rep'],family=x['covered_families'],size=len(x['orbit']),zero=x['zero_span_rank'],verified=x['verified_rank19_by']),flush=True)
 with a.out.open('x') as q:json.dump(dict(source=str(a.source),cases=len(ids),verified_isomorphisms=len(N),distinct_groups_under_proved_maps=len(H),orbits=O,maps=N,scope='Every claimed map is verified by independently applying two invertible binary matrices and checking all fourteen transformed slice rows are contained in the target row space. Orbits are inclusions under these proven maps; inequivalence of differing colour groups follows from the invariant, but is not needed for the search reduction.'),q,separators=(',',':'));q.write('\n')
if __name__=='__main__':main()
