"""Find rational rank-two matrices in the sixteen non-binary-secant residues."""
import argparse,collections,itertools,json,math,random,time
from pathlib import Path
import numpy as np
import sympy as sp
from flint import fmpz_mat,nmod_mat
ap=argparse.ArgumentParser()
ap.add_argument('--tag',required=True)
ap.add_argument('--seconds',type=int,default=80)
a=ap.parse_args();deadline=time.monotonic()+a.seconds;rng=random.Random(3106)
A=json.load(open('FMM-A1209-rank2-rational-secant-tangent-cover.json'))
G=json.load(open('FMM-A1162-saturated-segre-1-a.json'))
Q=json.load(open('FMM-A1176-binary-rank2-quotient-occupation.json'))
L=np.array(G['lattice_basis'],dtype=np.int64)
W=[np.array(V,dtype=np.int64)for V in Q['quotient_functionals']]
d,e=15,11
P=sp.Matrix(G['lattice_basis']).T
def bits(b):
    while b:
        h=b&-b;yield h.bit_length()-1;b^=h
def prim(x):
    D=math.lcm(*(int(t.q)for t in x));u=[int(t*D)for t in x]
    g=math.gcd(*u);assert g
    if next(q for q in u if q)<0:g=-g
    return tuple(v//g for v in u)
def col(X):return sp.Matrix.hstack(*X)
def span(U,axis):
    # All matrices in L with columns (or rows) in the two-space U are rank≤2.
    K=fmpz_mat(U);n=K.ncols()
    F,k=K.nullspace();assert k==n-2
    W0=np.array([[int(F[i,j])for i in range(n)]for j in range(k)],dtype=np.int64)
    T=L.reshape(len(L),d,e)
    if axis==0: M=np.einsum('ki,tij->kjt',W0,T,optimize=False).reshape(-1,len(L))
    else:M=np.einsum('kj,tij->kit',W0,T,optimize=False).reshape(-1,len(L))
    Z,k=fmpz_mat(M.tolist()).nullspace()
    V=[prim([sp.Integer(Z[i,j])for i in range(len(L))])for j in range(k)]
    return tuple(sorted(V))
def active(v):
    x=np.array(v,dtype=np.int64)
    return sum(bool(np.any(M@x))for M in W)
def sco(v,z,R):
    h=L.T@v
    M=fmpz_mat(h.reshape(d,e).tolist())
    p=nmod_mat(h.reshape(d,e).tolist(),103).rank()
    if p>2:return
    q=M.rank()
    if q!=2:return
    v=prim(list(map(sp.Integer,v)))
    assert z==sum(1<<j for j,t in enumerate(v)if t%2)
    if v in R:return
    R[v]=active(v)
def variants(z):
    K=list(bits(z));Ix=range(1<<(len(K)-1))
    if len(Ix)>256:Ix=rng.sample(Ix,256)
    for x in Ix:
        r=np.zeros(L.shape[0],dtype=np.int64);r[K[0]]=1
        for j,k in enumerate(K[1:]):r[k]=1-2*(x>>j&1)
        yield r
def reshape(v):return (P*sp.Matrix(v)).reshape(d,e)
E0=[]
for item in A['rank2_residues']:
    if item['covered_dim']:continue
    z=item['mask'];R={}
    for v in variants(z):
        if time.monotonic()>deadline:break
        sco(v,z,R)
        if R:
            # One zero-coordinate perturbation crosses the signed representatives.
            for j in range(len(v)):
                if v[j]:continue
                for d0 in (-2,2):
                    u=v.copy();u[j]=d0;sco(u,z,R)
    K={}
    for v in sorted(R,key=lambda q:sum(map(abs,q)))[:8]:
        if time.monotonic()>deadline:break
        M=reshape(v)
        for i in [0,1]:
            U=(M if i==0 else M.T).columnspace()
            assert len(U)==2
            D=span([list(prim(z))for z in U],i)
            if D:K[i,D]=1
    print(z,'centers',len(R),'caps',dict(collections.Counter(R.values())),'family dimensions',sorted(set((i,len(D))for i,D in K)),flush=True)
    E0.append(dict(residue=z,exterior_tangent=item['tangent'],samples=[[list(v),r]for v,r in sorted(R.items())],
                   constant_factor_span_families=[[i,[list(x)for x in D]]for i,D in K]))
    if time.monotonic()>deadline:break
with Path(f'FMM-A1230-exact-nonsecant-rank2-signed-{a.tag}.json').open('x')as file:
    json.dump(E0,file,separators=(',',':'));file.write('\n')
print('completed',len(E0),flush=True)
