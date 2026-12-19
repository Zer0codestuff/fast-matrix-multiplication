"""Find quadratic exact certificates L² in the span of rank-one minors via modular prefilter."""
from pathlib import Path
from itertools import product,combinations,combinations_with_replacement,permutations
from sympy import Matrix
from fmm_ballard_standard_cyclic_two_fixed import seed
import math,argparse, json,random, numpy as np
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--source',required=True)
P.add_argument('--seedfile');P.add_argument('--max-support',type=int,default=5);P.add_argument('--max-minor',type=int,default=4);P.add_argument('--exclude')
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
if a.exclude:
 E={tuple(r['ids']) for r in json.loads(Path(a.exclude).read_text())}
 records=[r for r in records if tuple(r['ids']) not in E]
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

def determinant_coeffs(M,k):
    b,c,n=M.shape
    rows=list(combinations(range(b),k));cols=list(combinations(range(c),k))
    mono=list(combinations_with_replacement(range(n),k))
    index=[(r,s) for r,s in product(rows,cols)]
    ii=np.asarray([r for r,s in index]);jj=np.asarray([s for r,s in index])
    P=[(pi,1-2*(sum(pi[i]>pi[j] for i,j in combinations(range(k),2))%2)) for pi in permutations(range(k))]
    G=np.zeros((len(index),len(mono)),dtype=np.int64)
    for i,m in enumerate(mono):
        Q=np.asarray(sorted(set(permutations(m))),dtype=np.int64)
        for pi,sgn in P:
            # Rows of shape (number of minors, k) and all assignments of monomial factors.
            v=M[ii[:,None,:],jj[:,None,list(pi)],Q[None,:,:]]
            G[:,i]+=sgn*np.sum(np.prod(v,axis=2),axis=1)
    return G,mono,index
O=[];tries=0
for r in records:
 ids=r['ids'];goal=r['goal'];W=[terms[ids,m,:].T for m in range(3)]
 W=[V[[j for j,k in piv(V.T)[1]],:] for V in W]
 hit=False;tried=False
 for m in sorted(range(3),key=lambda j:-W[j].shape[0]):
    A,B,C=[W[(m+j)%3] for j in range(3)];n,b,c=A.shape[0],B.shape[0],C.shape[0]
    k=goal-n+2
    if not 2<=k<=min(a.max_minor,b,c):continue
    M=np.einsum('ir,jr,kr->jki',A,B,C);tried=True
    G,mons,locs=determinant_coeffs(M,k)
    R,pivots=piv(G);profile=[q for _,q in pivots]
    H=np.asarray(mons)
    mul=np.asarray([math.factorial(k)//math.prod(math.factorial(m.count(i)) for i in set(m)) for m in mons],dtype=np.int64)
    for s in range(1,a.max_support+1):
        U=candidates(n,s)
        V=np.prod(U[:,H],axis=2)*mul[None,:]
        Z0=V.copy()%p
        for z,(pos,_) in enumerate(pivots):Z0[:,pos:]=(Z0[:,pos:]-Z0[:,pos,None]*R[z,pos:][None,:])%p
        for f in np.flatnonzero(np.all(Z0==0,axis=1)):
            cer=exact(G,locs,profile,V[f],mons,U[f])
            if cer is None:continue
            O.append(dict(ids=ids,mode=m,linear=[str(v) for v in U[f]],power=k,certificate=cer));hit=True;break
        if hit:break
    if hit:break
 if tried:tries+=1
 if tries%25==0 and tries:
    print('tested',tries,'proved by minor-power',len(O),flush=True)
    Path(a.out).write_text(json.dumps(O,indent=2))
Path(a.out).write_text(json.dumps(O,indent=2))
print('tested',tries,'proved by minor-power',len(O),flush=True)
