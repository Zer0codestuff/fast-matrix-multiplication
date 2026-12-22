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
    K=np.zeros((N+1,4096),np.int64)
    G=[]
    for n in range(N+1):
        H=np.zeros((33,4,4,4,4),np.int64)
        for i in range(n+1):H+=np.einsum('hij,hkl->hijkl',U[i],V[n-i])
        G.append(H%p)
        for i in range(n+1):
            K[n]+=np.einsum('hijkl,hmn->ilknmj',G[i],W[n-i]).reshape(-1)
        K[n]%=p
    return K

def pair(R,S,I):
    return (np.einsum('ti,tj->tij',R[:,0],S[:,1]),
            R.reshape(48,16)[:,I[:,0]]*S.reshape(48,16)[:,I[:,1]])
def trailing(P,C,I,sg):
    a,b=P
    R=np.einsum('tij,tk->ijk',a,C[:,2]).reshape(-1)
    H=np.sum((b*C.reshape(48,16)[:,I[:,2]]*sg).reshape(48,16,6),axis=2).reshape(-1)
    return np.r_[R,H]
def pa(A,B,p):
    return ((A[0]+B[0])%p,(A[1]+B[1])%p)

def fit(G,prime):
    from flint import nmod_poly
    P=prime
    def bm(stream):
        C=[1];B=[1];m=0;b=1
        for n,s in enumerate(stream):
            m+=1
            q=(s+sum(x*y for x,y in zip(C[1:],stream[n-1::-1])))%P if n else s%P
            if not q:continue
            R=C.copy();a=q*pow(b,-1,P)%P
            C=C+[0]*max(0,m+len(B)-len(C))
            for j,u in enumerate(B):C[j+m]=(C[j+m]-a*u)%P
            if len(C)>len(R):B=R;b=q;m=0
        return nmod_poly(C,P)
    Y=[nmod_poly([1],P)for a in range(3)];obs=[]
    for i,stream in enumerate(zip(*G)):
        if not any(stream):continue
        D=bm(stream);R=nmod_poly(list(stream),P);N=(D*R).truncate(len(stream))
        if D.degree()+N.degree()>=len(stream)-3:
            obs.append([i,D.degree(),N.degree()]);continue
        a=i%48//16
        Y[a]=(Y[a]*D)//Y[a].gcd(D)
    C=[f.coeffs()for f in Y]
    print('positive recurrence entries',768-len(obs),'global denominator degrees',[p.degree()for p in Y], 'uncertain',obs[:6],flush=True)
    return dict(converged_denominators=[list(map(int,p))for p in C],uncertain=obs)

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
    Jf=M[:,f].copy()%p
    M=M[:,cols]%p
    H=mod(M[rows],p).inv()
    U0=np.zeros_like(T,dtype=np.int64).reshape(-1);U0[f]=1
    U0[cols]=np.array((H*mod((-Jf[rows]%p).reshape(-1,1),p)).entries(),np.int64)
    assert not np.any((M@U0[cols]+Jf)%p)
    assert U0[2]
    Y,_,D,_,_,_,_=prepare()
    out=[]
    seeds=[tuple(argv.seed)] if argv.seed else [(1,2,-2,3,5,-4),(2,-3,4,1,-1,2),(-2,-5,3,-4,-1,1)]
    for seed in seeds:
      E0=residual(sections(Y,D,seed,p,N),p,N)*d%p
      E=np.hstack((E0,np.zeros((N+1,768),np.int64)))
      assert np.array_equal(eq(T,T,T,I,sg,p),E[0]),np.count_nonzero(eq(T,T,T,I,sg,p)-E[0])
      S=[T.astype(np.int64)%p];T2=pair(S[0],S[0],I);P=[(T2[0]%p,T2[1]%p)]
      for n in range(1,N+1):
        rhs=E[n].copy()
        Q=(np.zeros_like(P[0][0]),np.zeros_like(P[0][1]))
        for i in range(1,n):Q=pa(Q,pair(S[i],S[n-i],I),p)
        rhs-=trailing(Q,S[0],I,sg)
        for i in range(1,n):rhs-=trailing(P[i],S[n-i],I,sg)
        rhs%=p
        X=np.array((H*mod(rhs[rows].reshape(-1,1),p)).entries(),np.int64)
        delta=(M@X-rhs)%p
        print(seed,'order',n,'bad',np.count_nonzero(delta),flush=True)
        if np.any(delta):
            q=int(np.flatnonzero(delta)[0]);obs=dict(prime=p,seed=seed,order=n,row=q,residue=int(delta[q]))
            print('OBSTRUCTION',obs,flush=True)
            out.append(obs);break
        v=np.zeros_like(T).reshape(-1).astype(np.int64);v[cols]=X
        u=int(S[n-1][0,0,3])-int(n==1)
        # Reproduces D901 exactly on the p0=p1=p2=0 axis.
        t=(argv.free*u-int(v[2]))*pow(int(U0[2]),-1,p)%p
        v=(v+t*U0)%p
        S.append(v.reshape(T.shape))
        P.append(pa(pa(Q,pair(S[0],S[n],I),p),pair(S[n],S[0],I),p))
      else:
        F=np.stack(S).reshape(N+1,768).tolist()
        s=fit(G=F,prime=p)
        out.append(dict(prime=p,seed=seed,orders_verified=N,jet_coefficients=F,denominator_scout=s))
    s=json.dumps(dict(free_core_gauge_parameter_linear=argv.free,prime=p,rank=len(cols),trials=out),indent=2)+'\n'
    f='scout-D944-DPS48-fast-gauged-core-jets-p'+str(p)+'-f'+str(argv.free)+'.json';Path(f).write_text(s)
    print(f,flush=True)
if __name__=='__main__':
    import argparse
    p0=argparse.ArgumentParser()
    p0.add_argument('--seed',type=int,nargs=6)
    p0.add_argument('--free',type=int,default=1);p0.add_argument('--order',type=int,default=14);p0.add_argument('--prime',type=int,default=1009)
    main(p0.parse_args())
