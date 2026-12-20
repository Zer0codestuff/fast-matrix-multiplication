"""Finite two-adic rank-two lifts; no asymptotic inference from unfinished states."""
import argparse,collections,itertools,json,math,random,time
from pathlib import Path
import numpy as np
from flint import fmpz_mat,nmod_mat
ap=argparse.ArgumentParser()
ap.add_argument('--tag',required=True)
ap.add_argument('--depth',type=int,default=5)
ap.add_argument('--max-states',type=int,default=20000)
ap.add_argument('--seconds',type=int,default=40)
a=ap.parse_args();deadline=time.monotonic()+a.seconds;rng=random.Random(3107)
A=json.load(open('FMM-A1209-rank2-rational-secant-tangent-cover.json'))
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
Q=json.load(open('FMM-A1176-binary-rank2-quotient-occupation.json'))
L=np.array(G['lattice_basis'],dtype=np.int64)
W=[np.array(V,dtype=np.int64)for V in Q['quotient_functionals']]
d,e=15,11
def mb(x):return sum(1<<j for j,t in enumerate(x) if int(t)&1)
def bits(b):
    while b:
        h=b&-b;yield h.bit_length()-1;b^=h
def gf2(V):
    R={};K=[]
    for i,x in enumerate(V):
        y=1<<i
        while x:
            k=x.bit_length()-1
            if k not in R:R[k]=x,y;break
            u,v=R[k];x^=u;y^=v
        if not x:K.append(y)
    return R,K
def cover(z,R):
    y=0
    while z:
        j=z.bit_length()-1
        if j not in R:return None
        a,b=R[j];z^=a;y^=b
    return y
def allxor(K):
    X=[0]
    for v in K:X+=[p^v for p in X]
    return X
def num(M,I,J):
    P=M[np.ix_(I,J)];D=int(P[0,0]*P[1,1]-P[0,1]*P[1,0])
    Adj=np.array([[P[1,1],-P[0,1]],[-P[1,0],P[0,0]]],dtype=np.int64)
    return (D*M-M[:,J]@Adj@M[I,:]).reshape(-1)
D0=[]
I0=list(itertools.combinations(range(d),2));J0=list(itertools.combinations(range(e),2))
for item in A['rank2_residues']:
    if item['covered_dim']:continue
    z=item['mask'];p=next(bits(z))
    v0=np.array([z>>j&1 for j in range(len(L))],dtype=np.int64);X=(v0@L).reshape(d,e)
    i,j=next((i,j)for i,j in itertools.product(I0,J0)if int(X[i[0],j[0]]*X[i[1],j[1]]-X[i[0],j[1]]*X[i[1],j[0]])&1)
    i,j=list(i),list(j);I=[t for t in range(len(L))if t!=p]
    F=num(X,i,j)
    assert not mb(F)
    J=[]
    for k in I:
        Y=num(X+2*L[k].reshape(d,e),i,j)-F
        assert not mb(Y)
        J.append(mb(Y//2))
    K,ker=gf2(J)
    assert len(ker)==item['tangent']-1
    V=allxor(ker);S=[list(map(int,v0))]
    depthlog=[];alive=True;stopped=False;centers={}
    for s in range(1,a.depth):
        m=1<<s
        N=[]
        for u in S:
            f=num((np.array(u,dtype=np.int64)@L).reshape(d,e),i,j)
            assert all(int(x)%m==0 for x in f)
            c=cover(mb(f//m),K)
            if c is None:continue
            for b in V:
                w=u.copy()
                for j0 in bits(c^b):w[I[j0]]+=m
                N.append(w)
            if len(N)>a.max_states or time.monotonic()>deadline:
                stopped=True;break
        depthlog.append([s+1,len(N),not stopped])
        S=N
        if not S or stopped:break
        if s>2:continue
        for u in S:
            k=2*m
            U=[int(t) if t<m else int(t)-k for t in u]
            IJ=[i0 for i0,x0 in enumerate(U)if x0==-m]
            weights=list(range(1<<len(IJ)))[:512]
            for b in weights:
                w=U.copy()
                for i0 in bits(b):w[IJ[i0]]=m
                h=(np.array(w,dtype=np.int64)@L).reshape(d,e)
                if nmod_mat(h.tolist(),103).rank()>2:continue
                if fmpz_mat(h.tolist()).rank()==2:
                    v=tuple(w);x=np.array(v,dtype=np.int64);centers[v]=sum(bool(np.any(M@x))for M in W)
    print(z,'lift counts',depthlog,'exact balanced reps',dict(collections.Counter(centers.values())),flush=True)
    D0.append(dict(residue=z,depths=depthlog,pivot_coeff=p,pivot_rows=i,pivot_cols=j,
                   exact_centers=[[list(x),v]for x,v in centers.items()],states=S,complete=not stopped))
    if time.monotonic()>deadline:break
with Path(f'FMM-A1231-two-adic-rank2-nonsecant-lifts-{a.tag}.json').open('x')as file:
    json.dump(D0,file,separators=(',',':'));file.write('\n')
print('completed',len(D0),flush=True)
