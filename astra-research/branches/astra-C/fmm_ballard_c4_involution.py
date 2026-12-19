"""Reproduce the published C4×C3 formula and remove a fixed term under its C2 subgroup."""
import argparse,json
from itertools import product,combinations
from pathlib import Path
import numpy as np
from sympy import Matrix
from fmm_v4_laderman_search import Model

def base():
    g=np.array([[0,0,-1],[1,0,-1],[0,1,-1]],dtype=int)
    gi=np.array(Matrix(g.tolist()).inv().tolist(),dtype=int);assert np.array_equal(g@gi,np.eye(3,dtype=int))
    assert np.array_equal(np.linalg.matrix_power(g,4),np.eye(3,dtype=int))
    B0=np.array([[0,1,0],[0,1,0],[0,0,0]],dtype=int)
    B1=np.array([[1,0,0],[0,0,0],[0,0,0]],dtype=int)
    B2=np.array([[0,-1,0],[1,-1,0],[0,0,0]],dtype=int)
    X=np.array([[0,0,0],[0,0,1],[0,0,0]],dtype=int)
    Y=np.array([[0,0,0],[0,0,0],[-1,1,0]],dtype=int)
    Z=np.array([[0,0,0],[0,1,-1],[0,1,-1]],dtype=int)
    def cyc(s):return [[s[(j+i)%3] for j in range(3)] for i in range(3)]
    def conj(T,n):
        A=np.linalg.matrix_power(g,n);B=np.linalg.matrix_power(gi,n)
        return np.array([A@M@B for M in T])
    defs=[(1,[-g,g,g]),(2,[B0]*3),(4,[B1]*3),(4,[B2]*3)]
    R=[conj(T,h) for n,T in defs for h in range(n)]
    R.extend(conj(T,h) for T in cyc([X,Y,Z]) for h in range(4))
    T=np.array(R).reshape(23,3,9)
    M=np.einsum('ia,ib,ic->abc',T[:,0],T[:,1],T[:,2]);assert all(M[a,b,c]==(a%3==b//3 and b%3==c//3 and c%3==a//3) for a,b,c in np.ndindex(*M.shape))
    K={tuple(x.ravel()):i for i,x in enumerate(R)}
    p=[K[tuple(conj(T,2).ravel())] for T in R]
    assert all(p[p[i]]==i for i in range(23))
    A=-g@g
    B=Matrix(np.eye(3,dtype=int).tolist())
    P=Matrix(A.tolist())
    U=Matrix.hstack(*(list((P-B).nullspace())+list((P+B).nullspace())))
    assert U.inv()*P*U==Matrix.diag(1,1,-1)
    return g,R,p,U

def model():
    g,R,p,U=base()
    H=np.array([[0,0,1]]*3)
    Gs=np.array([(H[f,:,None]^H[(f+1)%3,None,:]).ravel() for f in range(3)])
    specs=[];done=set()
    for i,j in enumerate(p):
        if i in done:continue
        done.update((i,j))
        A=[U.inv()*Matrix(M.tolist())*U for M in R[i]]
        Z=np.array([np.array(M.tolist(),dtype=float).ravel() for M in A])
        if i==j:
            onset=[np.flatnonzero(Z[f])[0] for f in range(3)]
            mask=(Gs==np.array([Gs[f,k] for f,k in enumerate(onset)])[:,None]);assert not Z[~mask].any()
        else:mask=np.ones((3,9),dtype=bool)
        specs.append(([i] if i==j else [i,j],[],Z,mask))
    equations=[p for p in product(range(9),repeat=3) if Gs[0,p[0]]^Gs[1,p[1]]^Gs[2,p[2]]==0]
    target=[int(a%3==b//3 and b%3==c//3 and c%3==a//3) for a,b,c in equations]
    return specs,np.array(equations).T,np.array(target,float)

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--runs',type=int,default=5)
    P.add_argument('--gn',type=int,default=360);a=P.parse_args()
    X,F,R=model();anchor=Model(X,F,R);assert np.max(np.abs(anchor.f(anchor.U0)))<1e-12
    print('anchor',anchor.rank,len(F.T),'orbit sizes',anchor.sizes,flush=True)
    S=Path(a.out);o=[];B=float('inf');rng=np.random.default_rng(970099)
    for k,item in enumerate(X):
        if len(item[0])!=1:continue
        M=Model(X[:k]+X[k+1:],F,R)
        assert M.rank==22
        for ri in range(a.runs):
            u=M.U0.copy()
            if ri:u+=rng.normal(scale=.13+ri*.11,size=len(u))
            p=M.refine(u,R,a.gn).x
            u=M.normalized(p);err=float(np.linalg.norm(M.f(u)))
            z=dict(fixed_removed=item[0],restart=ri,error=err,max=float(np.max(np.abs(u))))
            o.append(z);print(z,flush=True)
            if err<B:
                B=err
                np.savez_compressed(S.with_suffix('.best.npz'),u=u,mask=M.mask,eq=F,E=R,error=err,orbit_sizes=M.sizes)
            S.write_text(json.dumps(dict(records=o,best=B,exact=False),indent=2))
