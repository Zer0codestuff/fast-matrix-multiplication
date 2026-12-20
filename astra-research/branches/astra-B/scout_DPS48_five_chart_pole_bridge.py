"""Simultaneous boundary escapes in the exact DPS five-parameter chart."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import comb
from flint import nmod_mat
import numpy as np
from scout_DPS48_transported_pair_mixing import rank
from slp_tools import tensor_ok
import json,time,sys
D=json.loads(Path('DPS48-FIVE-PARAMETER-CHART-EXACT.json').read_bytes());p=65521
P0=json.loads(Path('DPS48-F37-PROJECTOR-SURFACE-EXACT.json').read_bytes())
L=set(json.loads(Path('DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json').read_bytes())['partial_slots'])
def fm(z):
    x=F(z);return x.numerator*pow(x.denominator,-1,p)%p
def arrays():
    G=sorted(set(tuple(A[:4])for W in D['numerators']for R in W for Q in R for A in Q))
    ix={g:i for i,g in enumerate(G)};X=np.zeros((3,768,len(G)),dtype=np.int64)
    for a,W in enumerate(D['numerators']):
        for r,R in enumerate(W):
            for i,Q in enumerate(R):
                for *g,v in Q:X[a,r*16+i,ix[tuple(g)]]=fm(v)*pow(8,-sum(g),p)%p
    A=X[0].reshape((48,16,len(G)));B=X[1].reshape((48,16,len(G)))
    Pa,Qb=[np.asarray([[fm(x)for x in R]for R in W],dtype=np.int64)for W in P0['projectors']]
    A1=np.einsum('ij,rjk->rik',Pa,A,optimize=True)%p
    B1=np.einsum('ij,rjk->rik',Qb,B,optimize=True)%p
    C=X[2].reshape((48,16,len(G)))
    return G,((A-A1)%p,A1,(B-B1)%p,B1,C),X
def basis(G,pts,slope):
    R={}
    for i,(x,y) in enumerate(zip(pts,slope,strict=True)):
        U=[]
        for n in range(4):
            W=np.array([comb(n,z)*pow(x,n-z,p)*pow(y,z,p)%p for z in range(n+1)],dtype=np.int64)
            U.append(W)
        R[i]=U
    X=np.zeros((len(G),13),dtype=np.int64)
    for i,g in enumerate(G):
        U=R[0][g[0]]
        for j,k in enumerate(g[1:],1):U=np.convolve(U,R[j][k])%p
        X[i,:len(U)]=U
    return X
def val(M,X):
    A=M@X%p;nz=np.any(A!=0,axis=1)
    return np.where(nz.any(axis=1),nz.argmax(axis=1),1000)
def check(G,K,X0,pts,slope):
    m=sum(abs(x)==1 and y!=0 for x,y in zip(pts,slope,strict=True))
    X=basis(G,pts,slope);D0=val(X0[0].reshape((48,16,len(G))),X)
    E0=val(X0[1].reshape((48,16,len(G))),X)
    C=val(K[4],X)-m
    if any(D0[r]+E0[r]+C[r]<0 for r in range(48)if r not in L):return 'outside pole',None
    A=[val(Q,X)for Q in K[:4]];d=-1000;u=1000
    for r in L:
        for i,j in product(range(2),repeat=2):
            a,b,c=int(A[i][r]),int(A[2+j][r]),int(C[r]);e=j-i;z=a+b+c
            if a>=1000 or b>=1000 or c>=900:continue
            if e==0 and z<0:return 'constant pole',None
            if e==-1:u=min(u,z)
            if e==1:d=max(d,-z)
    if d>u:return 'interval empty',None
    R=[]
    for k in sorted({max(-100,d),min(100,u),(d+u)//2}):
        if not d<=k<=u:continue
        w=[int(min(A[0][r],A[1][r]-k)+min(A[2][r],A[3][r]+k)+C[r])if r in L else int(D0[r]+E0[r]+C[r])for r in range(48)]
        if min(w)>=0:R.append((k,sum(v>0 for v in w)))
    return 'feasible',dict(inputs=pts,slopes=slope,possible_interval=(d,u),candidates=R)
def go(scale):
    G,A,V=arrays();H=Counter();E=[];t0=time.monotonic()
    P=[-1,0,1]if scale>1 else [-2,-1,0,1,2]
    for T in product(P,repeat=4):
        if not any(abs(x)==1 for x in T):continue
        Q=[((0,)if abs(x)!=1 else tuple(range(1,scale+1))+tuple(range(-1,-scale-1,-1)))for x in T]
        if scale==1:Q=[((0,)if abs(x)!=1 else (1,))for x in T]
        for s in product(*Q):
            q,r=check(G,A,V,T,s);H[q]+=1
            if r is not None:E.append(r)
        if sum(H.values())%300==0:print('scanned',sum(H.values()),H,time.monotonic()-t0,flush=True)
    Path(f'DPS48-FIVE-CHART-POLE-BRIDGE-scale{scale}.json').write_text(json.dumps(dict(histogram=H,candidates=E,scope='modular necessary termwise valuations, no physical gauge, s/t/u/w affine polynomial paths; all candidate v exponents solved exactly from integer bounds'),indent=2)+'\n')
    print(H,'candidate endpoints',len(E),'max alive drop',max((c[1]for e in E for c in e['candidates']),default=None),'seconds',time.monotonic()-t0,flush=True)
if __name__=='__main__':go(int(sys.argv[1])if len(sys.argv)>1 else 1)
