"""Orbit-constrained pilot for MM_3. Numerical candidates never count as identities."""
import argparse,json,os
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares

def blocks():
    return [(p,q,(-p-q)%3) for p in range(3) for q in range(3)]
T=np.zeros((3,3,3,3,3))
for p,q,r in blocks():
    for i in range(3):
        T[p,q,i,(i+p)%3,(i+p+q)%3]=1
# tensor rotation X->Y->Z never changes grade value; index order cyclically rotates.
BLS=blocks()

def normal(U,F):
    for j in range(U.shape[-1]):
        t=np.linalg.norm(U[:,:,:,j],axis=(1,2))
        t=np.maximum(t,1e-12)
        scale=np.prod(t)**(1/3)/t
        U[:,:,:,j]*=scale[:,None,None]
    if F.size:
        t=np.maximum(np.linalg.norm(F,axis=1),1e-12)
        F*=((np.prod(t)**(1/3)/t)[:,None])

def fun(U,F,single):
    out=np.zeros_like(T,dtype=U.dtype)
    for p,q,r in BLS:
        out[p,q]=np.einsum('it,jt,kt->ijk',U[0,p],U[1,q],U[2,r])
        if (p,q,r)==single:
            out[p,q]+=np.einsum('i,j,k->ijk',*F)
    return (out-T).ravel()

def ls_sweep(U,F,single,ridge):
    R=U.shape[-1]
    for f in range(3):
        ff=(f+1)%3; fff=(f+2)%3
        for g in range(3):
            rows=[]; rhs=[]
            cur=U[f,g]
            one=len(single)>0 and single[f]==g
            for block in BLS:
                if block[f]!=g:continue
                h,l=block[ff],block[fff]
                blockrows=np.einsum('jt,kt->jkt',U[ff,h],U[fff,l]).reshape(9,R)
                if one:
                    orow=np.outer(F[ff],F[fff]).reshape(9,1) if block==single else np.zeros((9,1))
                    blockrows=np.concatenate((blockrows,orow),axis=1)
                rows.append(blockrows)
                rhs.append(np.transpose(T[block[0],block[1]],(f,ff,fff)).reshape(3,9).T)
            A=np.concatenate(rows); B=np.concatenate(rhs)
            if ridge>0:
                damp=np.sqrt(ridge)
                guess=np.concatenate((cur,F[f,:,None]),axis=1) if one else cur
                A=np.concatenate((A,damp*np.eye(A.shape[1])));B=np.concatenate((B,damp*guess.T))
            Q=np.linalg.lstsq(A,B,rcond=1e-11)[0].T
            U[f,g]=Q[:,:R]
            if one:F[f]=Q[:,R]
    normal(U,F)

def optimize(U,F,single,steps):
    R=U.shape[-1]; n=U.size
    K=np.indices((3,3,3)).reshape(3,27)
    SE=np.arange(243).reshape(9,27)
    ui=np.arange(n).reshape(U.shape)
    fi=np.arange(F.size).reshape(F.shape)+n
    def unpack(x):return x[:n].reshape(U.shape),x[n:].reshape(F.shape)
    def f(x):return fun(*unpack(x),single)
    def jac(x):
        U,F=unpack(x)
        O=np.zeros((243,n+F.size))
        for t,block in enumerate(BLS):
            row=SE[t]
            for a in range(3):
                b=(a+1)%3; c=(a+2)%3
                inds=ui[a,block[a],K[a],:]
                mat=U[b,block[b],K[b],:]*U[c,block[c],K[c],:]
                O[row[:,None],inds]=mat
                if block==single:O[row,fi[a,K[a]]]=F[b,K[b]]*F[c,K[c]]
        return O
    rec=least_squares(f,np.concatenate((U.ravel(),F.ravel())),jac=jac,method='trf',max_nfev=steps,ftol=1e-12,gtol=1e-11,xtol=1e-12)
    return float(np.linalg.norm(rec.fun)), *unpack(rec.x)

def parse():
    p=argparse.ArgumentParser()
    p.add_argument('--orbits',type=int,default=7)
    p.add_argument('--grade',default='000',help='empty for no fixed term')
    p.add_argument('--seeds',type=int,default=24)
    p.add_argument('--iters',type=int,default=700)
    p.add_argument('--refine',type=int,default=250)
    p.add_argument('--offset',type=int,default=0)
    p.add_argument('--out',required=True)
    return p.parse_args()

if __name__=='__main__':
    args=parse()
    grade=tuple(map(int,args.grade))
    assert not grade or (len(grade)==3 and sum(grade)%3==0)
    path=Path(args.out)
    best=9e99; records=[]
    for seed in range(args.offset,args.offset+args.seeds):
        R=np.random.default_rng(seed)
        U=R.standard_normal((3,3,3,args.orbits))*.45
        F=R.standard_normal((3,3))*.45 if grade else np.zeros((0,3))
        for it in range(args.iters):
            ls_sweep(U,F,grade,1e-5 if it<100 else 1e-8)
            if it%100==99 and np.linalg.norm(fun(U,F,grade))<1e-8: break
        pre=float(np.linalg.norm(fun(U,F,grade)))
        val,U,F=optimize(U,F,grade,args.refine)
        records.append(dict(seed=seed,als=pre,refined=val))
        print(records[-1],flush=True)
        if val<best:
            best=val
            np.savez_compressed(path.with_suffix('.best.npz'), U=U,F=F,grade=grade,seed=seed,error=best)
        path.write_text(json.dumps(dict(records=records,best=best,exact=False,grade=grade,orbits=args.orbits),indent=2))
