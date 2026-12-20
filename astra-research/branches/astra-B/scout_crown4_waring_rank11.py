"""Numerical scout for real Waring rank-11 crown4 (not a proof)."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from math import sqrt
import numpy as np
from scipy.optimize import least_squares
import json,time,sys
from audit_E35_nested_cross_koszul import coeff

def floatq(v):return float(F(v))
def main(N):
    l=4;q=11;d=7
    W=np.asarray([[float(z in (i,l+j))for z in range(2*l)if z!=l-1]for i,j in product(range(l),repeat=2)if i!=j])
    I=np.array(list(combinations_with_replacement(range(d),3)),dtype=np.int32);K=len(I)
    T0={ (i,j,k):w for i,j,k,w in coeff(l,0)[1]};T=np.array([T0.get(tuple(g),0)for g in I],dtype=np.float64)
    def obj(y):
        U=y.reshape(q,d)
        A=U[:,I[0:,0]];B=U[:,I[0:,1]];C0=U[:,I[0:,2]]
        return np.sum(A*B*C0,axis=0)-T
    masks=np.array([[np.arange(d)==i for i in g]for g in I],dtype=float)
    def jac(x):
        U=x.reshape(q,d)
        G=U[:,I[:,0]];H=U[:,I[:,1]];K0=U[:,I[:,2]]
        L=(G*H).T[:,:,None]*masks[:,2,None,:]+(G*K0).T[:,:,None]*masks[:,1,None,:]+(H*K0).T[:,:,None]*masks[:,0,None,:]
        return L.reshape(K,q*d)
    proj=[]
    for r in range(l):
        x=[float(i==r)-1/l for i in range(l)];g=np.vstack([np.asarray(x+[0]*l),np.asarray([0]*l+x),np.full(2*l,1/l)])
        H=np.delete(g,l-1,axis=1).T
        Q,_=np.linalg.qr(H);proj.append(np.eye(d)-Q@Q.T)
    def off(v):
        Y=v.reshape(q,d)
        return max(min(np.linalg.norm(P@x)for P in proj)/np.linalg.norm(x)for x in Y)
    tm=time.monotonic();rng=np.random.default_rng(952657);O=[]
    for i in range(N):
        scale=(0.05,0.15,0.35,0.6,1,1.5,2.0)[i%7]
        W0=np.delete(W,i%len(W),axis=0);U=W0+scale*rng.standard_normal(W0.shape)
        if i%7==6:U=rng.standard_normal(W0.shape)*.7
        r=least_squares(obj,U.ravel(),jac=jac,max_nfev=390,ftol=1e-11,xtol=1e-11,gtol=1e-12)
        e=float(np.linalg.norm(r.fun));z=float(off(r.x));R=dict(i=i,scale=scale,residual=e,off_local=z,nfev=r.nfev,time=time.monotonic()-tm)
        if e<1e-7:R['solution']=r.x.reshape(q,d).tolist()
        print({k:v for k,v in R.items()if k!='solution'},flush=True);O.append(R)
        Path('B-E35-CROWN4-RANK11-NUMERIC.json').write_text(json.dumps(O,indent=2)+'\n')
        if e<1e-8 and z>1e-4:break
if __name__=='__main__':main(int(sys.argv[1])if len(sys.argv)>1 else 28)
