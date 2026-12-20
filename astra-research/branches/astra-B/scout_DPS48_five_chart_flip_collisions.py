"""Finite-field sieve for one-leg collisions in the five-param DPS chart."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from itertools import product,combinations
import numpy as np
import json,time,sys

H=json.loads(Path('DPS48-FIVE-PARAMETER-CHART-EXACT.json').read_bytes());L=set(json.loads(Path('DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json').read_bytes())['partial_slots'])
G=json.loads(Path('DPS48-F37-PROJECTOR-SURFACE-EXACT.json').read_bytes())['projectors']
def fm(x,p):
    z=F(x);return z.numerator*pow(z.denominator,-1,p)%p
def data(a,p):
    W=H['numerators'][a];ex=sorted(set(tuple(U[:4])for T in W for R in T for U in R));I={u:i for i,u in enumerate(ex)}
    X=np.zeros((48,16,len(ex)),dtype=np.int64)
    for r,T in enumerate(W):
        for i,Q in enumerate(T):
            for *v,z in Q:X[r,i,I[tuple(v)]]=fm(z,p)
    return X,np.asarray(ex,dtype=np.int64)
def evaluate(X,E,t,p):
    W=np.asarray([np.prod([pow(int(x),int(y),p)for x,y in zip(t,e,strict=True)])%p for e in E],dtype=np.int64)
    return X@W%p
def collide(V,p):
    K={};Z=[];n=0
    for r,W in enumerate(V):
        j=next((k for k,x in enumerate(W)if x),-1)
        if j<0:n+=1;continue
        X=tuple(W*pow(int(W[j]),-1,p)%p)
        if X in K:
            Z.extend((q,r)for q in K[X]);K[X].append(r)
        else:K[X]=[r]
    return Z,n
def run(p,maxphase):
    W=[];tm=time.monotonic();B=[x for x in range(p)if (64*x*x-1)%p]
    for a in range(maxphase):
        X,E=data(a,p);Z=Counter();N=0;K={}
        if a<2:
            P=np.array([[fm(v,p)for v in R]for R in G[a]],dtype=np.int64)
            for s,t in product(B,repeat=2):
                U=evaluate(X,E,((s,t,0,0)if a==0 else (0,0,s,t)),p)
                e=U@P.T%p
                Q=np.zeros_like(U)
                for r in L:Q[r]=e[r]
                for v in range(1,p):
                    w=(pow(v,-1,p) if a==0 else v)-1
                    V=(U+w*Q)%p
                    R,n=collide(V,p);N+=n
                    for i,j in R:
                        Z[i,j]+=1
                        if (i,j)not in K:K[i,j]=[]
                        if len(K[i,j])<6:K[i,j].append((s,t,v))
        else:
            for y in product(B,repeat=4):
                U=evaluate(X,E,y,p);R,n=collide(U,p);N+=n
                for i,j in R:
                    Z[i,j]+=1
                    if (i,j)not in K:K[i,j]=[]
                    if len(K[i,j])<6:K[i,j].append(y)
        E=dict(phase=a,p=p,param_count=len(B)**(2 if a<2 else 4)*(p-1 if a<2 else 1),zero_factors=N,collision_pairs=len(Z),collision_count=sum(Z.values()),pairs=[dict(i=i,j=j,hits=z,samples=K[i,j])for (i,j),z in Z.most_common()])
        print({i:v for i,v in E.items()if i!='pairs'},time.monotonic()-tm,flush=True)
        W.append(E);Path(f'DPS48-FIVE-CHART-FLIP-COLLISIONS-p{p}.json').write_text(json.dumps(W,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2])if len(sys.argv)>2 else 3)
