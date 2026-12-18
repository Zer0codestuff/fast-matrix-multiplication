"""Look for fresh orbit-wide pair dependences after all four E20+B1 pivot removals."""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from time import perf_counter
from sympy import Matrix
import sys,json
from scout_B1_pair_orbit_kernels import data,prepare,scout,HERE
from e12_circuit import N
from finite_e20_d13_orbit_kernel import marked
from certify_B1_postmerge_symbolic import raw_relations,gauge,eval_at,tt


def q0(q,d):
    z=eval_at(q,d-6);return F(int(z.numerator),int(z.denominator))

def after(d):
    s,T,O,W,tags,S=data(d);R=raw_relations();H={marked(k,d,0)[0]:i for i,k in zip(S,tags) if not any(5<=v<d-1 for v in k[1])};G={i:marked(k,d,0)[0] for i,k in zip(S,tags)}
    P=[('boundary',(0,),12),('boundary',(1,),8),('boundary',(1,),11)];Q=[('boundary',(1,),1)];keep=set(S)
    for ix,U in ((1,P),(2,Q)):
        C=[{k:q0(v*gauge(k),d) for k,v in C.items()} for j,h,C in R if j==ix];M=Matrix([[C[i].get(t,0) for t in U] for i in range(len(C))]).inv();piv={H[k] for k in U};keep-=piv
        for l,t in enumerate(U):
            id0=H[t];F0=N(T[ix],O[ix][id0])
            J={k:sum((F(str(M[l,h]))*C[h].get(k,0) for h in range(len(C))),F(0)) for k in set().union(*(E.keys() for E in C))}
            for i in sorted(keep):
                k=G[i];z=J.get(k,0)
                if z:O[ix][i]=(N(T[ix],O[ix][i])-(z*W[id0]/W[i])*F0).x;assert O[ix][i]
    K=tuple(sorted(keep));assert len(K)==len(S)-4
    return s,T,O,W,[q for i,q in zip(S,tags) if i in keep],K

def run(d,p,ms):
    time=perf_counter();D=after(d);R=[]
    for m in ms:
        M=prepare(d,p,m,D)
        for j in range(3):
            R.append(scout(d,p,m,j,M));print('elapsed total',round(perf_counter()-time,1),flush=True)
            (HERE/f'E20-B1-after-four-pivots-pair-kernels-d{d}-p{p}-m{"-".join(map(str,ms))}.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),list(map(int,sys.argv[3].split(','))))
