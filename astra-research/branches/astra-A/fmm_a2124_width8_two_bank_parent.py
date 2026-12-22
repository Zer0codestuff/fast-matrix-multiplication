#!/usr/bin/env python3
'''Construct exact widened targets from KW153 and the published width-2 56 tape.'''
from fmm_a1984_KauersWood_667_restriction import data,verify,transpose
from fmm_a2039_KW_rational_conic_reduction import load
from itertools import product
from pathlib import Path
import random,json

def vbits(v):return sum((int(x)&1)<<i for i,x in enumerate(v))

def gauge(U,V,W,g):
    p,q=g;X=[U[6*p[i]+q[j]]for i,j in product(range(6),repeat=2)]
    Y=[V[2*q[j]+t]for j,t in product(range(6),range(2))]
    Z=[W[6*t+p[i]]for t,i in product(range(2),range(6))]
    # p and q are axis permutations from new indices to old; contract in new
    # coordinates, so each incidence remains the cyclic MM identity.
    return X,Y,Z

def main():
    a0='FMM-A2124-Lille-KauersMoosbauer-266-56-LRP.bz2';F,o,sha=data(a0,(2,6,6));assert len(F)==56
    G=[(B,transpose(C,2,6),A)for A,B,C in F]; assert verify([(A,B,transpose(W,2,6))for A,B,W in G],(6,6,2))==0
    out=[];rng=random.Random(2124)
    for i,(p,U) in zip(range(5),load()):
        U=[[ [int(x.get(k,0)) for k in range(36)]for x in t]for t in U]
        if len(U)!=153:continue
        assert verify([(A,B,transpose(W,6,6))for A,B,W in U],(6,6,6))==0
        B={vbits(A)for A,D,W in U};seen=[];best=-1;V0=None
        # Number of shared full literal A lines across the two column
        # blocks. Even a gauge of only the auxiliary width is exact.
        for k in range(1500):
            v=tuple(range(6));g=(v,v)if k==0 else (rng.sample(v,6),rng.sample(v,6))
            T=[gauge(A,D,W,g)for A,D,W in G];score=sum(vbits(A)in B for A,D,W in T)
            if score>best:V0=T;best=score;gb=g
        jobs=[G,V0]
        for j,V in enumerate(jobs):
            U0=[[a,[b[6*x+y] if y<6 else 0 for x,y in product(range(6),range(8))],w+[0]*12]for a,b,w in U]
            V1=[[a,[b[2*x+y-6] if y>=6 else 0 for x,y in product(range(6),range(8))],[0]*36+w]for a,b,w in V]
            O=U0+V1;assert len(O)==209 and verify([(a,b,transpose(w,8,6))for a,b,w in O],(6,6,8))==0
            name=f'FMM-A2124-lifted-exact-668-r209-{i}-{j}.txt'
            with Path(name).open('x')as file:
                file.write('6 6 8 209\n')
                for h in range(3):file.write(' '.join(str(x)for t in O for x in t[h])+'\n')
            out.append(dict(root=p,seed=name,Aoverlap=sum(vbits(A)in B for A,D,W in V),gauge=None if j==0 else gb))
        print(out[-2:],flush=True)
    Path('FMM-A2124-lifted-668-seeds-result.json').write_text(json.dumps(dict(source=a0,sha=sha,seeds=out),indent=2)+'\n')
if __name__=='__main__':main()
