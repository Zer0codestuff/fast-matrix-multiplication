#!/usr/bin/env python3
"""Contour moments, Gaussian profile and actual rounded matrix diagnostics."""
from fractions import Fraction as F
import itertools
import json
from math import comb, sqrt
from pathlib import Path
import numpy as np
from verify_actual_left_to_right_dot_rne import rn_store


def rgseq(n):
    def go(a,M):
        if len(a)==n:
            yield tuple(a)
        else:
            for j in range(M+2):
                yield from go(a+[j],max(M,j))
    return list(go([],-1))


def count_contours():
    out=[]
    total=0
    for k in range(1,7):
        reps=rgseq(k)
        wanted=0
        for A,B in itertools.product(reps,repeat=2):
            from collections import Counter
            c=Counter()
            for j in range(k):
                c[A[j],B[j]]+=1
                c[A[(j+1)%k],B[j]]+=1
            if len(c)==k and all(v==2 for v in c.values()) and max(A)+max(B)+2==k+1:
                wanted+=1
        assert wanted==comb(2*k,k)//(k+1)
        total+=len(reps)**2
        out.append([k,len(reps)**2,wanted])
    return dict(words=total,ordered_tree_counts=out)


def profile_2nd_exact():
    # Test the kernel formula on a rational, nonconstant latent graphon.
    W=[[F(1,16),F(1,8)],[F(1,12),F(1,5)]]
    A=[F(1,3),F(2,3)]; B=[F(1,4),F(3,4)]
    dA=[sum(B[j]*W[i][j] for j in range(2)) for i in range(2)]
    dB=[sum(A[i]*W[i][j] for i in range(2)) for j in range(2)]
    mu=sum(p*d for p,d in zip(A,dA))
    m4=0
    for i,j,k in itertools.product(range(2),repeat=3):
        m4+=A[i]*B[j]*B[k]*W[i][j]*W[i][k]
        m4+=B[i]*A[j]*A[k]*W[j][i]*W[k][i]
    va=sum(p*(d-mu)**2 for p,d in zip(A,dA))
    vb=sum(p*(d-mu)**2 for p,d in zip(B,dB))
    assert m4==2*mu**2+va+vb and min(va,vb)>0
    return dict(m2=str(mu),m4=str(m4),gap=str(m4-2*mu**2),vA=str(va),vB=str(vb))


def V_tree(A,tau):
    L=A.shape[1].bit_length()-1
    G=A.copy()
    U=G+tau*2.0**(-L/2)>0
    q=np.full_like(G,.5)
    V=np.zeros(G.shape[0])
    for d in reversed(range(L)):
        G=(G[:,::2]+G[:,1::2])/sqrt(2)
        a,b=q[:,::2],q[:,1::2]
        I,J=U[:,::2],U[:,1::2]
        U=G+tau*2.0**(-d/2)>0
        isame=(I==J)
        assert np.all(U[isame]==I[isame])
        low=np.where(I,b,a)
        T=np.where(isame,a+b-2*a*b,np.where(U,(1-low)/2,low))
        Q=np.where(~isame & U,low,0)
        q=(1-T)/2
        V+=2.0**(-2*d)*(np.where(U,1,.25)*(T/4+Q/16)).sum(axis=1)
    return V


def gaussian(batch=128,reps=96,L=9):
    rng=np.random.default_rng(8143)
    w=1<<L
    ma,mb=1.25,1.6
    va,vb=1/48,4/75
    s=sqrt(mb*mb*va+ma*ma*vb+va*vb)
    a,b,c=mb*sqrt(va)/s,ma*sqrt(vb)/s,sqrt(va*vb)/s
    tab=[]
    for _ in range(reps):
        X,Y,Z=rng.standard_normal(size=(3,batch,w))
        base=a*X+b*Y+c*Z
        v=V_tree(base,0)
        va=V_tree(a*X+b*rng.standard_normal((batch,w))+c*rng.standard_normal((batch,w)),0)
        vb=V_tree(b*Y+a*rng.standard_normal((batch,w))+c*rng.standard_normal((batch,w)),0)
        # No shared root (mutant), identical marginal distributions.
        u=rng.permutation(vb)
        row=X.mean(axis=1,keepdims=True)
        condition=[V_tree(base+a*(z/sqrt(w)-row),0).mean() for z in [-10,0,10]]
        tab.append([v.mean(),va.mean(),vb.mean(),(v*va).mean(),(v*vb).mean(),
             (v*u).mean(),*condition])
    tab=np.asarray(tab)
    v=tab.mean(axis=0)
    ca=v[3]-v[0]*v[1]; cb=v[4]-v[0]*v[2]
    control=v[5]-v[0]*v[2]
    assert v[-3]<.08 and v[-1]>.19
    assert min(ca,cb)>0 and max(abs(control),.00001)<min(ca,cb)/4
    return dict(depth=L,samples=batch*reps,m2=float(v[0]),row_var=float(ca),col_var=float(cb),
                no_shared_macro_cov=float(control),predicted_ratio_4th_over_2nd_squared=float(2+(ca+cb)/v[0]**2),
                conditional_Aroot_minus10_0_plus10=v[-3:].tolist())


def physical(kind,n,w,p,nrep,seed):
    H=1<<(p-1)
    rng=np.random.default_rng(seed)
    a,b = (3*H//2, (6*H+2)//5) if kind=='boundary' else (2*H,H)
    mu=(H+a-1)*(b+2*H-1)/(4*H*H)
    out={}
    rows=[]
    for _ in range(nrep):
        X=rng.integers(H,a,(n,w),dtype=np.int64)
        Y=rng.integers(b,2*H,(n,w),dtype=np.int64)
        E=np.empty((n,n))
        for i in range(0,n,4):
            W=X[i:i+4,None,:]*Y[None,:,:]
            Q=W.sum(axis=-1)
            assert np.max(Q)<2**53
            S=rn_store(W,p)
            while S.shape[-1]>1:
                S=rn_store(S[...,::2]+S[...,1::2],p)
            E[i:i+4,:]=(S[...,0]-Q)/(2*w*H)
        Gram=E@E.T/n
        m2=float(np.trace(Gram)/n)
        m4=float(np.sum(Gram*Gram)/n)
        F=E*E
        R=float(np.sum(F.sum(axis=1)**2)); C=float(np.sum(F.sum(axis=0)**2))
        D=float(np.sum(F*F))
        U=(float(np.sum(F))**2-R-C+D)/(n*n*(n-1)**2)
        carr=(R-D)/(n*n*(n-1))-U
        ccol=(C-D)/(n*n*(n-1))-U
        rows.append(dict(m2=m2,m4=m4,ratio=m4/m2**2,row_cov=carr,col_cov=ccol))
    out.update(kind=kind,n=n,w=w,p=p,mu=mu,products=n*n*w*nrep,rows=rows)
    out.update({k:sum(r[k] for r in rows)/nrep for k in rows[0]})
    return out


if __name__=='__main__':
    out=dict(exact_contours=count_contours(),rational_profile=profile_2nd_exact(),gaussian=gaussian(),
             physical=[physical(k,64,512,20,3,s) for k,s in [('boundary',3421),('interior',32389)]])
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    print(json.dumps(out,indent=2))
