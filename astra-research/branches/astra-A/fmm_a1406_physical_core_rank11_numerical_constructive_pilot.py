"""Bounded rank-11 construction pilot; numerical fits are never reported as exact."""
from pathlib import Path
import itertools as it,json,random,time
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import least_squares

def read():
 D=json.loads(Path('FMM-A1404-projected-physical-core-exact-seeds-result.json').read_text())[-1]
 z=np.zeros(D['shape']);X={tuple(x):Q(a)for x,a in D['tensor']}
 for t,v in X.items():z[t]=float(v)
 R=[]
 for A in D['seeds']:
    s=[np.zeros((n,len(A['terms'])))for n in D['shape']]
    for j,U in enumerate(A['terms']):
        for i,W in enumerate(U):
            for k,v in W:s[i][k,j]=float(Q(v))
    R.append((A['type'],A['mode'],s))
 return z,X,D['shape'],R
def resid(Y,T):
 return (np.einsum('ir,jr,kr->ijk',*Y,optimize=True)-T).reshape(-1)
def balance(A):
    n=np.array([np.linalg.norm(X,axis=0)for X in A]);p=np.maximum(np.prod(n,axis=0)**(1/3),1e-14)
    return [A[i]*(p/np.maximum(n[i],1e-14))for i in range(3)]
def als(T,A,N=400):
    V=[np.moveaxis(T,j,0).reshape(T.shape[j],-1)for j in range(3)]
    A=balance(A)
    for it0 in range(N):
        for h in range(3):
            i,j=[i for i in range(3)if i!=h]
            B=np.einsum('ir,jr->ijr',A[i],A[j]).reshape(-1,A[0].shape[1])
            A[h]=np.linalg.lstsq(B,V[h].T,rcond=1e-12)[0].T
        if it0%10==0:
            A=balance(A)
            if np.linalg.norm(resid(A,T))<1e-9:break
    return A,float(np.linalg.norm(resid(A,T)))
def gauge(A):
    Z=[X.copy()for X in A]
    for j in range(A[0].shape[1]):
        for h in (1,2):
            i=int(np.argmax(np.abs(Z[h][:,j])));v=Z[h][i,j]
            if abs(v)>1e-12:Z[h][:,j]/=v;Z[0][:,j]*=v
    return Z
def exact(A,X):
    A=gauge(A)
    for D in (6,12,24,64,256,1024,4096):
        F=[]
        for i in range(A[0].shape[1]):
            F.append([{j:Q(float(v)).limit_denominator(D)for j,v in enumerate(W[:,i])if Q(float(v)).limit_denominator(D)}for W in A])
        Y={}
        for U in F:
            for t in it.product(*(u.keys()for u in U)):
                Y[t]=Y.get(t,Q(0))+U[0][t[0]]*U[1][t[1]]*U[2][t[2]]
        if {t:v for t,v in Y.items()if v}==X:return [[[j,str(z)]for j,z in W.items()]for W in F]
def main():
    T,X,D,R=read();rr=np.random.default_rng(1406);clock=time.monotonic();best=1e9;log=[];top=[]
    for run in range(180):
        if time.monotonic()-clock>105:break
        typ,mode,A=R[run%len(R)]
        r=A[0].shape[1]
        if run<72 and typ=='stock':keep=[i for i in range(r)if i!=((run//6)%r)]
        else:keep=rr.choice(r,size=11,replace=False)
        if run>30 and run%11==0:A=[rr.normal(size=(d,11))/2 for d in D]
        elif run>36 and run%5==0 and top:
            B=top[int(rr.integers(len(top)))][1];A=[W+rr.normal(scale=0.1+0.02*(run%5),size=W.shape)for W in B]
        else:
            eps=[0.0,0.008,0.02,0.05,0.1][(run//12)%5]
            A=[W[:,keep].copy()+rr.normal(scale=eps,size=(W.shape[0],11))for W in A]
        A,err=als(T,A,550 if run<60 else 900)
        log.append(dict(run=run,seed=typ,mode=mode,residual=err,maxprod=float(max(np.prod([np.linalg.norm(U,axis=0)for U in A],axis=0)))))
        if err<best:
            best=err;print(run,typ,'best',best,'maxprod',log[-1]['maxprod'],flush=True)
        if len(top)<8 or err<top[-1][0]:
            top.append((err,A));top.sort(key=lambda t:t[0]);top=top[:8]
        if err<1e-6:
            W=exact(A,X)
            if W:
                with Path('FMM-A1406-exact-rank11-compact-physical-core.json').open('x')as file:json.dump(dict(terms=W,shape=D,nnz=len(X)),file)
                print('exact compact rank11 verified',flush=True);return
    with Path('FMM-A1406-physical-core-rank11-numerical-pilot-result.json').open('x')as file:
        json.dump(dict(best=best,exact=False,details=log,top=[(r,[w.tolist()for w in W])for r,W in top]),file)
if __name__=='__main__':main()
