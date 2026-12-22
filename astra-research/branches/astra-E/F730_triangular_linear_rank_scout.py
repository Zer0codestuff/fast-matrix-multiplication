"""Finite exact scout for bounded-rank linear flattenings of the triangular mask."""
import argparse, itertools, json
from collections import Counter
import numpy as np
P=101
inv=np.array([0]+[pow(i,-1,P) for i in range(1,P)])
def red(x):
    x=np.array(x,dtype=np.int64,copy=True)%P
    row=0;piv=[]
    for c in range(x.shape[1]):
        nz=np.flatnonzero(x[row:,c])
        if nz.size:
            i=row+nz[0]
            x[[row,i]]=x[[i,row]]
            x[row]=x[row]*inv[x[row,c]]%P
            a=x[:,c].copy();a[row]=0
            x=(x-a[:,None]*x[row])%P
            piv.append(c);row+=1
            if row==x.shape[0]:break
    return x,piv
def ns(x):
    y,piv=red(x);m=y.shape[1]
    free=sorted(set(range(m))-set(piv));z=np.zeros((len(free),m),dtype=np.int64)
    z[:,free]=np.eye(len(free),dtype=np.int64)
    z[:,piv]=-y[:len(piv),free].T%P
    return z
def rank(x):return len(red(x)[1])
def scout(L):
    r,m=L[0].shape
    if not r:return None
    mat=np.zeros((6*m,3*r),dtype=np.int64)
    for j in range(3):mat[j*m:(j+1)*m,j*r:(j+1)*r]=L[j].T
    for k,(i,j) in enumerate(itertools.combinations(range(3),2),3):
        mat[k*m:(k+1)*m,i*r:(i+1)*r]=L[j].T
        mat[k*m:(k+1)*m,j*r:(j+1)*r]=L[i].T
    R=np.split(ns(mat),3,axis=1);w=R[0].shape[0]
    if not w:return None
    a,b,d=L; A,B,D=R
    zm=np.zeros((w,m),dtype=np.int64);zr=np.zeros((r,r),dtype=np.int64)
    H=np.block([[a,b,d,zr],[zm,-A@d,zm,B],[zm,zm,zm,D]])
    return rank(H),r,R
def gen(rng,m,rels,style):
    shape=(rels,3*m);x=np.zeros(shape,dtype=np.int64)
    for i in range(rels):
        if style=='simple':
            a=rng.integers(-1,2,size=3);b=rng.integers(-1,2,size=m)
            if np.any(a) and np.any(b):x[i]=np.kron(a,b)
        else:
            degree=min(3*m,int(rng.integers(1,1+{'two':2,'three':3,'four':4,'full':3*m}[style])))
            j=rng.choice(3*m,degree,replace=False);x[i,j]=rng.choice([-1,1],degree)
    return x
def main():
    a=argparse.ArgumentParser();a.add_argument('--trials',type=int,default=8000);a.add_argument('--seed',type=int,default=730);a.add_argument('--output',default='F730-triangular-linear-rank-scout.json');args=a.parse_args()
    rng=np.random.default_rng(args.seed);hist=Counter();best=None;targets=Counter()
    for i in range(args.trials):
        m=int(rng.integers(1,9));rels=int(rng.integers(0,3*m));style=['simple','two','three','four','full'][i%5]
        U=gen(rng,m,rels,style);L=np.split(ns(U),3,axis=1)
        v=scout(L)
        if v:
            h,r,R=v; hist[str((m,r,h-2*r))]+=1
            if best is None or h*best['r']>best['h']*r:best=dict(h=h,r=r,i=i,m=m,style=style,U=U.tolist(),L=[x.tolist() for x in L],R=[x.tolist() for x in R])
            if h>2*r:
                targets[str((h,r))]+=1
                print('WIN',i,m,h,r,style,flush=True)
                break
    out=dict(field=P,trials=i+1,hist=hist,best=best,targets=targets)
    with open(args.output,'w') as f:json.dump(out,f,sort_keys=True,indent=2)
    print({k:v for k,v in out.items() if k!='hist' and k!='best'})
    print({k:v for k,v in best.items() if k not in ('U','L','R')})
if __name__=='__main__':main()
