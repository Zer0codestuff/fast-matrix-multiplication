"""Find quadratic exact certificates L² in the span of rank-one minors via modular prefilter."""
from pathlib import Path
from itertools import product,combinations,combinations_with_replacement
from sympy import Matrix
from fmm_ballard_standard_cyclic_two_fixed import seed
import argparse, json,random, numpy as np
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--source',required=True)
P.add_argument('--seedfile');P.add_argument('--max-support',type=int,default=5)
a=P.parse_args()
F,U=seed();terms=[[x.tolist()]*3 for x in F]
for uu in (U[:3],U[3:]):
    for w in range(3):
        for v in uu:
            terms.append([v[(j-w)%3].tolist() for j in range(3)])
if a.seedfile:
    S=[list(map(int,l.split())) for l in Path(a.seedfile).read_text().splitlines()]
    terms=[[q[1:],S[S[q[0]][0]][1:],S[q[0]][1:]] for q in S]
terms=np.asarray(terms,dtype=np.int64)
records=json.loads(Path(a.source).read_text())['survivors'];p=65521
def piv(A):
    B=np.asarray(A,dtype=np.int64)%p
    rp=np.arange(len(B));k0=0;rows=[]
    for j in range(B.shape[1]):
        q=np.flatnonzero(B[k0:,j])
        if not len(q):continue
        i=k0+q[0];B[[i,k0],:]=B[[k0,i],:];rp[[i,k0]]=rp[[k0,i]]
        B[k0,:]=B[k0,:]*pow(int(B[k0,j]),-1,p)%p
        B[k0+1:,j:]=(B[k0+1:,j:]-B[k0+1:,j,None]*B[k0,j:][None,:])%p
        rows.append((j,int(rp[k0])));k0+=1
        if k0==len(rp):break
    return B[:k0],rows
def candidates(n,sz):
    V=[]
    for S in combinations(range(n),sz):
      for q in product((1,-1),repeat=sz-1):
        a0=[0]*n
        for i,k in zip(S,(1,*q)):a0[i]=k
        V.append(a0)
    return np.asarray(V,dtype=np.int64)
def exact(G,locs,profile,q,mons,P0):
    F=Matrix(G[profile].tolist()).T
    try:y=F.gauss_jordan_solve(Matrix(q.tolist()))[0]
    except ValueError:return
    assert F*y==Matrix(q.tolist())
    return [dict(minor=locs[m],monomial=[0]*len(P0),coeff=str(v)) for m,v in zip(profile,y) if v]
O=[];tries=0
for r in records:
 ids=r['ids'];goal=r['goal'];W=[terms[ids,m,:].T for m in range(3)]
 W=[V[[j for j,k in piv(V.T)[1]],:] for V in W]
 hit=False
 for m in range(3):
    A,B,C=[W[(m+j)%3] for j in range(3)];n,b,c=A.shape[0],B.shape[0],C.shape[0]
    if n!=goal:continue
    M=np.einsum('ir,jr,kr->jki',A,B,C)
    mons=list(combinations_with_replacement(range(n),2))
    locs=[(i,j,k,l) for (i,j),(k,l) in product(combinations(range(b),2),combinations(range(c),2))]
    loc=np.asarray(locs).T;i,j,k,l=loc
    X=M[i,k];Y=M[j,l];Z=M[i,l];Q0=M[j,k]
    G=np.asarray([X[:,a0]*Y[:,b0]-Z[:,a0]*Q0[:,b0]+(a0!=b0)*(X[:,b0]*Y[:,a0]-Z[:,b0]*Q0[:,a0]) for a0,b0 in mons]).T
    R,pivots=piv(G);profile=[q for _,q in pivots]
    H=np.asarray(mons).T;I,J=H
    for s in range(1,a.max_support+1):
        U=candidates(n,s)
        V=U[:,I]*U[:,J]*(1+(I!=J))[None,:]
        Z0=V.copy()%p
        for z,(pos,_) in enumerate(pivots):Z0[:,pos:]=(Z0[:,pos:]-Z0[:,pos,None]*R[z,pos:][None,:])%p
        for f in np.flatnonzero(np.all(Z0==0,axis=1)):
            cer=exact(G,locs,profile,V[f],mons,U[f])
            if cer is None:continue
            O.append(dict(ids=ids,mode=m,linear=[str(v) for v in U[f]],power=2,certificate=cer));hit=True;break
        if hit:break
    if hit:break
 if any(V.shape[0]==goal for V in W):tries+=1
 if tries%25==0 and tries:
    print('critical',tries,'proved by square',len(O),flush=True)
    Path(a.out).write_text(json.dumps(O,indent=2))
Path(a.out).write_text(json.dumps(O,indent=2))
print('critical',tries,'proved by square',len(O),flush=True)
