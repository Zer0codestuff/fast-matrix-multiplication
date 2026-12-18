"""Finite-field local pair kernels of the exact 8-parameter, 56-product mixed packet."""
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product
from functools import lru_cache as memo
from pathlib import Path
from time import perf_counter
import json
import numpy as np
from flint import nmod_mat
from sympy import sympify
import five_cut_symbolic as z
from five_cut_symbolic import K,decode,eval_at
from edge_pair_symbolic_universal import setup
from partial_chain_symbolic import terminal_coords
from orbit_dependency_transport import active_order
from scout_one_vertex_pair_kernels import trace_post_e20
HERE=Path(__file__).resolve().parent

def select(M,p):
    A=np.array(M,dtype=np.int64)%p;n,q=A.shape;piv=[];rows=np.arange(n);r=0
    for j in range(q):
        E=np.flatnonzero(A[r:,j])
        if not len(E):continue
        i=r+int(E[0]);A[[r,i]]=A[[i,r]];rows[[r,i]]=rows[[i,r]]
        A[r]=A[r]*pow(int(A[r,j]),-1,p)%p
        if r+1<n:A[r+1:]=(A[r+1:]-A[r+1:,j:j+1]*A[r:r+1])%p
        r+=1;piv.append(j)
        if r==n:break
    return list(rows[:r]),piv

def aug_solve(A,b,p):
    Z=np.column_stack((A,b))%p;n,m=A.shape;r=0;positions=[]
    for j in range(m):
        E=np.flatnonzero(Z[r:,j])
        if not len(E):continue
        i=r+int(E[0]);Z[[r,i]]=Z[[i,r]];Z[r]=Z[r]*pow(int(Z[r,j]),-1,p)%p
        x=Z[:,j].copy();x[r]=0;Z=(Z-x[:,None]*Z[r:r+1])%p
        positions.append(j);r+=1
        if r==n:break
    if np.any(Z[r:,-1]):return
    v=np.zeros(m,dtype=np.int64)
    for i,j in enumerate(positions):v[j]=Z[i,-1]
    return v

def mat(A,p):return nmod_mat(np.array(A,dtype=np.int64).tolist(),p)

def search(D,mods,p,j):
    a,b=(j+1)%3,(j+2)%3;A,B=D[a],D[b]
    # Rows are exact pair coordinates in injected row restrictions.
    X=np.multiply.outer(A,B).transpose(0,2,1,3)
    N=X.shape[0]*X.shape[1];r=A.shape[1];assert r==56
    P0=np.column_stack([(X[:,:,i,i]%p).ravel() for i in range(r)]);S=[]
    for l,V in enumerate(mods):
        for i,k,H in V:
            if k==a:W=np.outer(sum(c*A[:,u] for u,c in H)%p,B[:,i]).ravel()%p
            elif k==b:W=np.outer(A[:,i],sum(c*B[:,u] for u,c in H)%p).ravel()%p
            else:continue
            if np.any(W):S.append((l,i,W))
    if not S:return dict(mode=j,rank_base=mat(P0,p).rank(),aux=0,overlap=0)
    L=np.column_stack([v for l,i,v in S]);U,M=select(L,p);V=L[:,M];W0=mat(V[U],p).inv()*mat(L[U],p)
    D0,dim=mat(np.column_stack((P0,V)),p).nullspace()
    Q=np.array([[int(D0[i,z]) for z in range(dim)] for i in range(r+len(M))],dtype=np.int64)
    print('mode',j,'raw rank',mat(P0,p).rank(),'aux',len(M),'overlap',dim,'prime',p,flush=True)
    F0=np.zeros((len(M),dim,1+len(mods)),dtype=np.int64)
    F0[:,:,0]=-Q[r:]%p
    for v,(l,i,A0) in enumerate(S):
        H=np.array([int(W0[k,v]) for k in range(len(M))],dtype=np.int64)
        F0[:,:,l+1]=(F0[:,:,l+1]+H[:,None]*Q[i][None,:])%p
    ans=dict(mode=j,rank_base=mat(P0,p).rank(),aux=len(M),overlap=dim,nonconstant=int(np.count_nonzero(F0[:,:,1:])),constant_rank=mat(F0[:,:,0],p).rank())
    if not dim or ans['nonconstant']==0:
        ans['all_parameters_full']=ans['constant_rank']==dim
        return ans
    if dim>8 or p**max(dim-1,0)>200000:
        ans['skipped_projective_search']=True
        return ans
    examined=0
    for b0 in range(dim):
        for Z in product(range(p),repeat=dim-b0-1):
            c=np.array([0]*b0+[1,*Z],dtype=np.int64)
            J=(F0.transpose(0,2,1)@c)%p;a=aug_solve(J[:,1:],-J[:,0]%p,p);examined+=1
            if a is not None:
                v=(Q[:r]@c)%p;assert np.any(v)
                ans['witness']=dict(parameters=a.tolist(),old_coefficients=v.tolist(),verified_pencil_zero=bool(not np.any((J[:,0]+J[:,1:]@a)%p)))
                ans['examined']=examined
                return ans
    ans['examined']=examined;ans['all_parameters_full']=True
    return ans

def run():
    t0=perf_counter();f=setup();d0=27;L=trace_post_e20(d0);S=json.load(open(HERE/'d27-mixed-edge-raw-form-template-candidates.json'));I=S['raw_ids'];G={i:k for k,i in enumerate(I)}
    sign=[]
    for W in S['candidate_directions']:
        c=abs(F(W[0]['relation'][0][1]));sign.append([(G[r['term']],r['mode'],[(G[t],int(F(w)/c)) for t,w in r['relation']]) for r in W])
    def coeff(i,j,u,v):
        raw,tag=L[I[i]];T=decode(tag);o=active_order(raw,d0)
        if tuple(o)==(6,5):
            def sw(u):return u[0],13-u[1] if u[1] in (6,7) else u[1]
            u,v=sw(u),sw(v)
        return f(j,T,u,v)
    A=[]
    for j in range(3):
        W=list(terminal_coords(('edge',(6,7),0),j,[set(),set(),{(0,2)}]));Z=[[coeff(i,j,u,v) for i in range(len(I))] for u,v in W];A.append(Z)
    print('symbolic coefficients prepared',list(map(len,A)),'sec',round(perf_counter()-t0,1),flush=True)
    @memo(None)
    def ev(v,d,p):
        n=eval_at(v,d-6);return int(n.numerator)*pow(int(n.denominator),-1,p)%p
    result=[]
    cases=[(p,a,next(d for d in range(10,10+p) if d%p==a)) for p in (5,7,11,13,17,19) for a in range(3,p)]
    for p,a,d in cases:
        E=[]
        try:
            for j in range(3):
                U=[[ev(v,d,p) for v in q] for q in A[j]];ids,_=select(U,p);E.append(np.array([U[i] for i in ids],dtype=np.int64))
        except (ValueError,ZeroDivisionError):
            print('nonregular prime case',p,a,d,flush=True);continue
        data=[search(E,sign,p,j) for j in range(3)]
        row=dict(prime=p,residue=a,d=d,local_results=data);result.append(row);print(row,'sec',round(perf_counter()-t0,1),flush=True)
        (HERE/'mixed-edge-small-characteristic-local-pencil-tests.json').write_text(json.dumps(result,indent=2))
if __name__=='__main__':run()
