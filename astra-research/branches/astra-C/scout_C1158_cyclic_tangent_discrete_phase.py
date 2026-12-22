#!/usr/bin/env python3
"""Discrete cyclic tangent/finite phase scout, rank of fixed remainder."""
import itertools, json
from pathlib import Path
import numpy as np
from scout_C1152_jain25_remove_one import data
from scout_C1154_octonion_cyclic7 import order7

H=np.array([1,2,4]);w=np.exp(2j*np.pi/7);tol=1e-8
PP=list(itertools.permutations(H.tolist()))
PAR=np.array([(-1)**sum(x>y for i,x in enumerate(v) for y in v[i+1:]) for v in PP])
DIMS=[list(z for z in range(3) if z!=i) for i in range(3)]

def period_candidates():
    for dt in itertools.product(range(7),repeat=3):
        d=np.array(dt)
        for t1,t2 in itertools.product(range(7),repeat=2):
            s=np.array([0,t1,t2])
            Cs=[]
            for r,(i,j) in enumerate(DIMS):
                winds=np.array([-d[i],-d[j],2*d[r]]) + s[i]+s[j]-2*s[r]
                so=-2*np.sum(w**(winds[:,None]*H[None,:]),axis=0)
                if np.max(abs(so-so[0]))>tol:break
                Cs.append(so[0])
            if len(Cs)<3 or min(abs(np.array(Cs)))<tol:continue
            u=np.array(Cs)
            if np.max(abs(abs(u)-abs(u[0])))>tol:continue
            D=np.prod(u)/(abs(u[0])**2)
            rho=np.sqrt((D/u).astype(complex))*abs(D)**(1/3.)
            if abs(np.prod(rho)-D)>tol:rho[2]*=-1
            if abs(np.prod(rho)-D)>tol:continue
            yield d,s,rho

def solve_zero_sector(f,t):
    # f: three frequency rows x three real coefficient columns.
    def raw(g):return np.vstack([g.real,g.imag])
    G=np.c_[raw(f),raw(-1j*f)]
    U,s,V=np.linalg.svd(G)
    nu=sum(s<tol)
    if nu !=2:return None
    x=V[-1,:3]
    b=f@x
    if np.max(abs(abs(b)-abs(b[0])))>tol or abs(b[0])<tol:return None
    delta=t[:,0]/b
    return delta/abs(delta[0]),(np.linalg.pinv(raw(f),rcond=1e-10)@raw(t/(delta/abs(delta[0]))[:,None]))

def main():
    _,T=data();TT,_,_=order7(T)
    W=np.zeros((8,8),complex);W[0,0]=1;W[1:,1:]=w**(-np.arange(7)[:,None]*np.arange(7)[None,:])/np.sqrt(7)
    F=np.einsum('pi,qj,rk,ijk->pqr',W,W,W,TT,optimize=True)
    desired=np.array([np.sqrt(7)*F[tuple(x+1 for x in v)] for v in PP])
    zero=[]
    for r,(i,j) in enumerate(DIMS):
        t=[]
        for k in H:
            ix=[0,0,0];ix[i]=k+1;ix[j]=8-k
            vals=[]
            for p0 in (0,1):ix[r]=p0;vals.append(np.sqrt(7)*F[tuple(ix)])
            t.append(vals)
        zero.append(np.array(t))
    counts=np.zeros(4,dtype=int);result=[]
    for d,s,rho in period_candidates():
        counts[0]+=1
        pure=np.array([2*np.sum(w**(-d*np.array(v)))+np.prod(rho)*w**(-s@np.array(v)) for v in PP])
        if max(abs(abs(pure)-abs(desired)))>tol:continue
        ratios=desired/pure
        if abs(np.prod(ratios[PAR>0])-np.prod(ratios[PAR<0]))>tol:continue
        counts[1]+=1
        dz=[];qz=[]
        for r,(i,j) in enumerate(DIMS):
            coeff=np.array([2*(w**(-d[i]*H)+w**(d[j]*H)),np.ones(3),rho[i]*rho[j].conjugate()*w**((s[j]-s[i])*H)]).T
            v=solve_zero_sector(coeff,zero[r])
            if v is None:break
            de,q=v
            dz.append(de);qz.append(q)
        if len(dz)<3:continue
        counts[2]+=1
        A1=np.array([dz[1],dz[0],np.ones(3,dtype=complex)])
        ratio=dz[1]/dz[0]/dz[2]
        if max(abs(ratio-ratio[0]))>tol:continue
        dz[2]*=ratio[0]
        # Rotate the chosen phase of the third zero vector solution consistently.
        r=2;i,j=DIMS[r]
        cc=np.array([2*(w**(-d[i]*H)+w**(d[j]*H)),np.ones(3),rho[i]*rho[j].conjugate()*w**((s[j]-s[i])*H)]).T
        g=zero[r]/dz[r][:,None]
        qz[2]=np.linalg.pinv(np.vstack([cc.real,cc.imag]),rcond=1e-10)@np.vstack([g.real,g.imag])
        rp=[rat/np.prod([A1[m,list(H).index(k)] for m,k in enumerate(v)]) for rat,v in zip(ratios,PP)]
        if max(abs(np.array(rp)-rp[0]))>tol:continue
        counts[3]+=1
        qz=np.array(qz)
        fixed=F[:2,:2,:2].real.copy()
        fixed-=np.einsum('i,j,k->ijk',qz[0,1],qz[1,0],qz[2,0])/np.sqrt(7)
        fixed-=np.einsum('i,j,k->ijk',qz[0,0],qz[1,1],qz[2,0])/np.sqrt(7)
        fixed-=np.einsum('i,j,k->ijk',qz[0,0],qz[1,0],qz[2,1])/np.sqrt(7)
        fixed-=np.einsum('i,j,k->ijk',qz[0,2],qz[1,2],qz[2,2])/np.sqrt(7)
        F0,F1=fixed
        l0=np.linalg.det(F0);l2=np.linalg.det(F1);l1=np.linalg.det(F0+F1)-l0-l2
        disc=l1*l1-4*l0*l2
        result.append(dict(d=d.tolist(),s=s.tolist(),rho=np.stack([rho.real,rho.imag],axis=1).tolist(),
                           fixed_norm=float(np.linalg.norm(fixed)),fixed_det_coeffs=[l0,l1,l2],disc=float(disc),
                           zero_vectors=qz.tolist()))
    print("counts",counts.tolist())
    print("fixed-norm range",min(z['fixed_norm'] for z in result),max(z['fixed_norm'] for z in result))
    print("discriminant range",min(z['disc'] for z in result),max(z['disc'] for z in result))
    Path("C-FMM-1158-CYCLIC-DISCRETE-PHASE-SCOUT.json").write_text(json.dumps(dict(numerical_phase_test_only=True,counts=counts.tolist(),results=result),indent=2)+"\n")
if __name__=="__main__":
    main()
