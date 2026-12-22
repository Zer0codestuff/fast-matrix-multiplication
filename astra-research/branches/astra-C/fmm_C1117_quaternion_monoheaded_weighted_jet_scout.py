"""Finite exact pilot for all-monoheaded r>1 distinct-lens seven-term charts.
Data basis (j,u^-1*j,u,1), char2. F16 is split: no nonsplit closure claimed.
"""
import numpy as np
from itertools import product
import argparse,json
Q=16
def mul(x,y):
    z=0
    while y:
        if y&1:z^=x
        x<<=1
        if x&Q:x^=0x13
        y>>=1
    return z
M=np.array([[mul(x,y) for y in range(Q)] for x in range(Q)],dtype=np.uint8)
INV=[0]+[next(y for y in range(1,Q) if M[x,y]==1) for x in range(1,Q)]
def fmul(x,y,a):
    return int(M[x&15,y&15]^M[a,M[x>>4,y>>4]])|(int(M[x&15,y>>4]^M[x>>4,y&15])<<4)
def der(x):return x&0xf0
def qmul(X,Y,a,b):
    f,g=X;h,k=Y
    return (fmul(f,h,a)^fmul(g,der(h),a)^fmul(b,fmul(g,k,a),a),
            fmul(f,k,a)^fmul(g,h,a)^fmul(g,k,a)^fmul(g,der(k),a))
# (g j)(h+k j) = g h j + g dh + g k(j+b)+g dk j
def Ttrace(X):return X[1]&15

def make(r,d,a,b,t):
    weights=[0,d,r+d,r+2*d];P=2*r+4*d
    QQ=[(0,1),(0,INV[a]<<4),(16,0),(1,0)]
    slots=list(product(range(4),repeat=3))
    T=np.array([Ttrace(qmul(qmul(QQ[i],QQ[j],a,b),QQ[k],a,b)) for i,j,k in slots],dtype=np.uint8)
    E=np.array([P-weights[i]-weights[j]-weights[k] for i,j,k in slots])
    assert not np.any(T[E<0]),[(slots[i],int(T[i]),int(E[i])) for i in np.flatnonzero((E<0)&(T!=0))]
    F0=np.zeros((3,4,7),dtype=np.uint8)
    for i,x in enumerate(t):
        F0[:,:,i]=[1,x,M[x,x],M[x,M[x,x]]]
        pro=1
        for j,y in enumerate(t):
            if i!=j:pro=int(M[pro,x^y])
        F0[2,:,i]=M[F0[2,:,i],INV[pro]]
    vals=lambda F:np.bitwise_xor.reduce(M[M[F[0,np.array(slots)[:,0]],F[1,np.array(slots)[:,1]]],F[2,np.array(slots)[:,2]]],axis=1)
    want=T*(E==0)
    assert np.array_equal(vals(F0)[E>=0],want[E>=0])
    Jac=np.zeros((64,84),dtype=np.uint8)
    for g,(i,j,k) in enumerate(slots):
        for h in range(7):
            Jac[g,i*7+h]=M[F0[1,j,h],F0[2,k,h]]
            Jac[g,28+j*7+h]=M[F0[0,i,h],F0[2,k,h]]
            Jac[g,56+k*7+h]=M[F0[0,i,h],F0[1,j,h]]
    return E,T,F0,slots,Jac

def prepare(A):
    A=A.copy();R,n=A.shape;pivs=[];U=np.eye(R,dtype=np.uint8);row=0
    for c in range(n):
        pos=np.flatnonzero(A[row:,c])
        if not len(pos):continue
        pos=pos[0]+row
        A[[row,pos]]=A[[pos,row]]
        U[[row,pos]]=U[[pos,row]]
        ic=INV[A[row,c]]
        A[row]=M[A[row],ic];U[row]=M[U[row],ic]
        js=np.flatnonzero(A[:,c]);js=js[js!=row]
        coeff=A[js,c].copy()
        A[js]^=M[coeff[:,None],A[row,None,:]]
        U[js]^=M[coeff[:,None],U[row,None,:]]
        pivs.append(c);row+=1
        if row==R:break
    free=np.setdiff1d(np.arange(n),np.array(pivs))
    A=A[:row][:,free]
    def solve(rhs,rng=None):
        rhs=np.bitwise_xor.reduce(M[U,rhs[None,:]],axis=1)
        if np.any(rhs[row:]):return None
        out=np.zeros(n,dtype=np.uint8)
        out[pivs]=rhs[:row]
        if rng is not None:
            out[free]=rng.integers(0,Q,len(free),dtype=np.uint8)
            out[pivs]^=np.bitwise_xor.reduce(M[A,out[free][None,:]],axis=1)
        return out
    return solve,row,len(free)

def scout(r,d,a,b,hits,trials,seed,nonzero1=False):
    E,T,F0,slots,J=make(r,d,a,b,range(7))
    ns=int(max(E))+1
    getidx=[np.array(slots)[:,i] for i in range(3)]
    def co(F,l):
        R=np.zeros(64,dtype=np.uint8)
        for i in range(l+1):
            for j in range(l-i+1):
                k=l-i-j
                if max(i,j,k)<len(F):
                    R^=np.bitwise_xor.reduce(M[M[F[i][0,getidx[0]],F[j][1,getidx[1]]],F[k][2,getidx[2]]],axis=1)
        return R
    JI=[E>=l for l in range(1,ns)]
    pre=[prepare(J[ix]) for ix in JI]
    rng=np.random.default_rng(seed)
    hist=np.zeros(ns,dtype=int);win=0
    for e in range(trials):
        F=[F0]
        for l,(solve,_,_) in enumerate(pre,1):
            rhs=co(F,l)^(T*(E==l))
            # Try near-symmetric first-order lifting, modifying subsequent free parameters.
            X=solve(rhs[JI[l-1]],None if l==1 and not nonzero1 else rng)
            if X is None:
                hist[l]+=1;break
            F.append(X.reshape(3,4,7))
        else:
            assert all(np.array_equal(co(F,l)[E>=l],(T*(E==l))[E>=l]) for l in range(ns))
            win+=1
            if win<=hits:
                with open(f'C-FMM-1117-r{r}d{d}-pilot{win}.json','w') as f:
                    json.dump(dict(r=r,d=d,a=a,b=b,t=list(range(7)),F=[x.tolist() for x in F],target=T.tolist(),weights=[0,d,r+d,r+2*d]),f,indent=2)
            if win>=hits:break
    ret=dict(r=r,d=d,a=a,b=b,tries=e+1,valid=win,nonzero1=nonzero1,
             fail=hist.tolist(),rank=[p[1] for p in pre],eq=[int(np.sum(ix)) for ix in JI],seed=seed)
    print(json.dumps(ret),flush=True)
    return ret
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--r',type=int,default=2);p.add_argument('--d',type=int,default=1)
    p.add_argument('--a',type=int,default=2);p.add_argument('--b',type=int,default=3)
    p.add_argument('--trials',type=int,default=300)
    p.add_argument('--seed',type=int,default=13)
    p.add_argument('--hits',type=int,default=1)
    p.add_argument('--nonzero1',action='store_true')
    scout(**vars(p.parse_args()))
