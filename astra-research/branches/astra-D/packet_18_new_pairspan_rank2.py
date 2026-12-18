"""Scout rank-two rational directions of B-image outside its six known Segre lines."""
from collections import defaultdict, Counter
from itertools import product,combinations
from pathlib import Path
import math,json
import numpy as np
from sympy import Matrix
from packet_18_saturated_segre_lifts import P,smith,projective
from packet_18_exact_segre_locus import reconstruct

def chart(M):
    n,m=M.shape
    for R in combinations(range(n),2):
        for C in combinations(range(m),2):
            A=M[np.ix_(R,C)]
            if (A[0,0]*A[1,1]-A[1,0]*A[0,1])%3:
                return R,C,[i for i in range(n) if i not in R],[j for j in range(m) if j not in C]
    return None

def schur(M,md,T,jac=False):
    R,C,U,V=T
    A=M[np.ix_(R,C)];B=M[np.ix_(R,V)];C0=M[np.ix_(U,C)];D=M[np.ix_(U,V)]
    d=pow(int(A[0,0]*A[1,1]-A[1,0]*A[0,1]),-1,md)
    Ai=d*np.array([[A[1,1],-A[0,1]],[-A[1,0],A[0,0]]])%md
    D0=(D-C0@Ai@B)%md
    if not jac:return D0
    L=np.zeros((len(U),len(R)+len(U)),dtype=np.int64);N=np.zeros((len(C)+len(V),len(V)),dtype=np.int64)
    L[:,U]=np.eye(len(U),dtype=np.int64);L[:,R]=-C0@Ai%md
    N[V,:]=np.eye(len(V),dtype=np.int64);N[C,:]=-Ai@B%md
    return D0,L,N

def solve(S,K,cap=8):
    r,n,m=S.shape
    count=Counter();out=[]
    for tt in projective(r):
        if not any(P.quotient(tt,K)):continue
        x=np.array(tt);M=np.einsum('t,tij->ij',x,S)%3
        R=chart(M)
        if R is None:continue
        G,L,N=schur(M,3,R,True)
        if G.any():continue
        count['rank2_residue_outside_hull']+=1
        j=next(i for i,v in enumerate(tt) if v)
        X=np.array([p[:j]+(0,)+p[j:] for p in product(range(3),repeat=r-1)])
        A=(X@np.einsum('ai,tij,jb->tab',L,S,N).reshape(r,-1))%3
        D=defaultdict(list)
        for t,h in zip(X,A):D[h.astype(np.int8).tobytes()].append(t)
        steps=[x];q=3;k=1
        for ell in range(2,cap+1):
            Q=[]
            for h in steps:
                V=np.einsum('t,tij->ij',h,S)%(3*q)
                a=schur(V,3*q,R);assert not (a%q).any()
                tar=(-a//q%3).astype(np.int8).ravel().tobytes()
                Q.extend(h+q*y for y in D.get(tar,[]))
                if len(Q)>4000:break
            if len(Q)>4000:
                count['branches_too_large']+=1;break
            q*=3;k=ell;steps=Q
            if not steps:
                count[f'kills_at_{ell}']+=1;break
        if not steps:continue
        exact=[]
        dense=[Matrix(n,m,s.ravel()) for s in S]
        for a in steps:
            c=[reconstruct(t,q) for t in a]
            if any(z is None for z in c):continue
            F=sum((z*A for z,A in zip(c,dense)),Matrix.zeros(n,m))
            if F.rank()!=2:continue
            exact.append([str(z) for z in c])
        if exact:
            count['rational_points']+=len(exact)
            out.append(dict(residue=tt,depth=k,rational_coefficients=exact,branches=len(steps)))
            print(out[-1],flush=True)
    return dict(counts=dict(count),verified_points=out)

if __name__=='__main__':
    Z=P.ZZ;F=np.transpose(Z,(1,2,0)).reshape(Z.shape[1],-1)
    w,B,C=smith(F.T.tolist())
    Q=json.load(open('packet_18_exact_segre_locus_result.json'))
    K=P.basis([p['residue'] for p in Q['solutions']])
    out=solve(np.asarray(B,dtype=np.int64).reshape(len(w),Z.shape[2],Z.shape[0]),K)
    print(out['counts'],flush=True)
    Path('packet_18_new_pairspan_rank2_result.json').write_text(json.dumps(out,indent=2)+'\n')
