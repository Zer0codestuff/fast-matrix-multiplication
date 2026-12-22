#!/usr/bin/env python3
"""Try combining two disjoint-vertex palette moduli; compare full Brent mod p."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json,numpy as np
from verify_D823_DPS48_stochastic_rounding_variance import load
from fractions import Fraction as Q
from flint import nmod_mat

p=1009
T=np.array([[[Q(x).numerator*pow(Q(x).denominator,-1,p)%p for x in A]for A in t]for t in load()],np.int64).reshape(48,3,4,4)
def mod(X):return nmod_mat(*X.shape,(X%p).flatten().tolist(),p)
def arr(X):return np.array(list(map(int,X.entries())),np.int64).reshape(X.nrows(),X.ncols())
def unit(m,k=None):
    if k is None:k=next(i for i,v in enumerate(m)if v)
    return tuple(m*pow(int(m[k]),-1,p)%p),k
def palette(T,j,col):
    B=T[:,j] if col else T[:,j].transpose(0,2,1)
    gs={}
    for i,M in enumerate(B[:32]):
        k=next(i for i in range(4)if M[:,i].any());u=unit(M[:,k])[0]
        if u not in gs:gs[u]=i
    return np.array(list(gs),np.int64),list(gs.values())
def chart(z,x,y):
    K=T.copy()
    d=sum(int(c)*pow(x,a,p)*pow(y,b,p)for (a,b),c in z['denominator'])%p
    if not d:return None
    acc=np.zeros(1536,np.int64)
    for (a,b),L in z['numerator']:
        q=pow(x,a,p)*pow(y,b,p)%p
        for i,v in L:acc[i]+=q*v
    A=(acc*pow(d*z.get('numerator_integer_scale',4),-1,p)%p).reshape(48,2,4,4)
    for g,j in enumerate(z['working_order'][:2]):K[:,j]=A[:,g]
    return K
C=[json.loads(Path(s).read_text()) for s in ('verify-D881-DPS48-fixed-U-rational-surface.json','verify-D883-DPS48-fixed-V-explicit-rational-surface.json')]
def fibers(A,j,k,CC,rows,axis,rk):
    S=A[k,j] if axis else A[k,j].T
    P=A[:,j] if axis else A[:,j].transpose(0,2,1)
    B=[]
    for i in rows:
        M=P[i];v=next(M[:,h]for h in range(4)if M[:,h].any());B.append(unit(v)[0])
    B=np.array(B,np.int64)
    assert mod(np.column_stack([S,B.T])).rank()==rk
    return B.T
def coeff(B,M,H,r):
    ii=next(list(X)for X in combinations(range(4),r)if mod(B[list(X)]).rank()==r)
    jj=next(list(X)for X in combinations(range(4),r)if mod(H[:,list(X)]).rank()==r)
    Z=arr(mod(B[ii]).inv()*mod(M[np.ix_(ii,jj)])*mod(H[:,jj]).inv())
    assert np.all(B@Z@H%p==M)
    return Z
def main():
 E=np.einsum('ti,tj,tk->ijk',*T.reshape(48,3,16).transpose(1,0,2))%p
 P0,p1=palette(T,2,True);Q0,q1=palette(T,2,False)
 for xx in [(5,7,9,17),(9,17,5,7),(9,17,9,17),(0,0,5,7),(5,7,0,0)]:
    A,B=[chart(z,*r)for z,r in zip(C,[xx[:2],xx[2:]])]
    H=T.copy();H[:,0]=B[:,0];H[:,1]=A[:,1]
    count=0;kdiff=Counter()
    for i,M in enumerate(T[:,2]):
       r=1+(i>=32)
       cc=[k for k,v in enumerate(P0)if mod(np.column_stack([M,v])).rank()==r]
       rr=[k for k,v in enumerate(Q0)if mod(np.column_stack([M.T,v])).rank()==r]
       assert len(cc)==len(rr)==r
       cp=[p1[k]for k in cc];rp=[q1[k]for k in rr]
       a=coeff(P0[cc].T,M,Q0[rr],r)
       c=fibers(A,2,i,cc,cp,True,r);e=fibers(A,2,i,rr,rp,False,r).T
       d=fibers(B,2,i,rr,rp,False,r).T;f=fibers(B,2,i,cc,cp,True,r)
       for X,H1 in ((c,P0[cc].T),(e,Q0[rr]),(d,Q0[rr]),(f,P0[cc].T)):
        kdiff[(i>=32,not np.array_equal(X,H1))]+=1
       b=coeff(c,A[i,2],e,r);q=coeff(f,B[i,2],d,r)
       R=np.zeros((r,r),np.int64)
       for j,k in zip(*np.where(a!=0)):R[j,k]=b[j,k]*q[j,k]*pow(int(a[j,k]),-1,p)%p
       assert not np.any(b[a==0]) and not np.any(q[a==0])
       H[i,2]=c@R@d%p
    N=np.einsum('ti,tj,tk->ijk',*H.reshape(48,3,16).transpose(1,0,2))%p
    print(xx,np.count_nonzero(E!=N),kdiff,flush=True)
if __name__=='__main__':main()
