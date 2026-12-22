#!/usr/bin/env python3
"""Modular jets of a rank-two 16-core in six independently varied exterior palettes."""
from pathlib import Path
import numpy as np,json
from itertools import product,combinations,permutations
from flint import nmod_mat
from verify_D873_DPS48_full_tangent import raw,mod
from scout_D935_DPS48_short_palette_kernel import prepare
from random import Random

def eq(W,U,V,I,sg,p):
    R=np.einsum('ti,tj,tk->ijk',W[:,0],U[:,1],V[:,2]).reshape(-1)%p
    A=W.reshape(48,16)[:,I[:,0]]
    B=U.reshape(48,16)[:,I[:,1]]
    C=V.reshape(48,16)[:,I[:,2]]
    H=np.sum((A*B*C*sg).reshape(48,16,6),axis=2)%p
    return np.r_[R,H.reshape(-1)]
def sections(P0,PP,seed,p,N):
    def evalmod(q):
        return int(q.numerator)*pow(int(q.denominator),-1,p)%p
    folds=[]
    for A,d,(x,y) in zip(P0,PP,np.array(seed).reshape(3,2)):
        k=1+max(sum(h)for f in A.flat for h in f.to_dict())
        U=np.zeros((k,33*16),np.int64)
        T=np.zeros(N+1,np.int64);D=np.zeros(N+1,np.int64)
        for t,f in enumerate(A.flat):
            for (i,j),q in f.to_dict().items():U[i+j,t]=(int(U[i+j,t])+evalmod(q)*pow(int(x),i,p)*pow(int(y),j,p))%p
        for (i,j),q in d.to_dict().items():D[i+j]=(int(D[i+j])+evalmod(q)*pow(int(x),i,p)*pow(int(y),j,p))%p
        inv=pow(int(D[0]),-1,p)
        V=np.zeros((N+1,33*16),np.int64)
        for i in range(N+1):
            V[i]=((U[i] if i<k else 0)-sum(int(D[j])*V[i-j] for j in range(1,i+1) if D[j]))*inv%p
        folds.append(V.reshape(N+1,33,4,4))
    return folds
def residual(A,p,N):
    U,V,W=A
    U=U.copy();U[:,1:]*=-1
    # Group the two local adjacent legs at each physical vertex.
    K=np.zeros((N+1,4096),np.int64)
    for i in range(N+1):
        for j in range(N-i+1):
            z=np.einsum('hij,hkl->hijkl',U[i],V[j])
            for k in range(N-i-j+1):
                K[i+j+k]+=np.einsum('hijkl,hmn->ilknmj',z,W[k]).reshape(-1)
        K%=p
    return K%p
def main(argv):
    N=argv.order;p=argv.prime
    TT,ds,J=raw();T=TT[32:]
    d=int(np.prod(ds))
    I=[];sg=[]
    for s in combinations(range(4),3):
      for t in combinations(range(4),3):
        for j in permutations(range(3)):
            i=s[0]*4+t[j[0]];k=s[1]*4+t[j[1]];l=s[2]*4+t[j[2]]
            I.append((i,k,l));sg.append((-1)**sum(j[a]>j[b]for a,b in combinations(range(3),2)))
    I=np.array(I,np.intp);sg=np.array(sg,np.int64)
    JJ=np.zeros((768,768),np.int64)
    for j,row in enumerate(T.reshape(48,16)):
      for k,((u,v,w),s) in enumerate(zip(I,sg)):
        JJ[16*j+k//6,16*j+u]+=s*row[v]*row[w]
        JJ[16*j+k//6,16*j+v]+=s*row[u]*row[w]
        JJ[16*j+k//6,16*j+w]+=s*row[u]*row[v]
    M=np.vstack((J[32*48:].T.astype(np.int64),JJ));assert M.shape==(4864,768)
    D0=json.loads(Path('verify-D896-fixed-rank-two-core-jets.json').read_bytes())
    cols=D0['selected_analytical_solve_cols'];rows=D0['selected_equations'];f=D0['parameter_coord']
    M=M[:,cols]%p
    H=mod(M[rows],p).inv()
    Y,_,D,_,_,_,_=prepare()
    out=[]
    seeds=[tuple(argv.seed)] if argv.seed else [(1,2,-2,3,5,-4),(2,-3,4,1,-1,2),(-2,-5,3,-4,-1,1)]
    for seed in seeds:
      E0=residual(sections(Y,D,seed,p,N),p,N)*d%p
      E=np.hstack((E0,np.zeros((N+1,768),np.int64)))
      assert np.array_equal(eq(T,T,T,I,sg,p),E[0]),np.count_nonzero(eq(T,T,T,I,sg,p)-E[0])
      S=[T.astype(np.int64)%p]
      for n in range(1,N+1):
        rhs=E[n].copy()
        for i in range(n):
          for j in range(n-i+1):
            k=n-i-j
            if j<n and k<n:rhs-=eq(S[i],S[j],S[k],I,sg,p)
        rhs%=p
        if n==1 and argv.free:
            DV=np.zeros_like(T);DV.reshape(-1)[f]=argv.free%p
            rhs=(rhs-eq(DV,T,T,I,sg,p)-eq(T,DV,T,I,sg,p)-eq(T,T,DV,I,sg,p))%p
        X=np.array((H*mod(rhs[rows].reshape(-1,1),p)).entries(),np.int64)
        delta=(M@X-rhs)%p
        print(seed,'order',n,'bad',np.count_nonzero(delta),flush=True)
        if np.any(delta):
            q=int(np.flatnonzero(delta)[0]);obs=dict(prime=p,seed=seed,order=n,row=q,residue=int(delta[q]))
            print('OBSTRUCTION',obs,flush=True)
            out.append(obs);break
        v=np.zeros_like(T).reshape(-1).astype(np.int64);v[cols]=X
        if n==1:v[f]=argv.free%p
        S.append(v.reshape(T.shape))
      else:out.append(dict(prime=p,seed=seed,orders_verified=N))
    s=json.dumps(dict(free_core_gauge_parameter_linear=argv.free,prime=p,rank=len(cols),trials=out),indent=2)+'\n'
    f='scout-D938-DPS48-profile-core-jets-p'+str(p)+'-f'+str(argv.free)+'.json';Path(f).write_text(s)
    print(f,flush=True)
if __name__=='__main__':
    import argparse
    p0=argparse.ArgumentParser()
    p0.add_argument('--seed',type=int,nargs=6)
    p0.add_argument('--free',type=int,default=0);p0.add_argument('--order',type=int,default=14);p0.add_argument('--prime',type=int,default=1009)
    main(p0.parse_args())
