#!/usr/bin/env python3
'''Compute and certify one-parameter series in the four-dimensional rational rank16 chart.'''
from pathlib import Path
from itertools import product
import sys,json,time,math
import numpy as np
from fractions import Fraction
from residual_public_rank16_exact_tangents import chart,D
from residual_public_rank16_obstructions import eliminate,mod

PRIMES=(1000003,1000033,1000037,1000039,1000081,1000099,1000117,1000121)
def rec(v,P):
    if v==0:return Fraction(0)
    x,y=P,v;a,b=0,1;B=math.isqrt(P//2)
    while y>B:
        q=x//y;x,y=y,x-q*y;a,b=b,a-q*b
    if not b or abs(b)>B or math.gcd(y,b)>1 or (y-b*v)%P:raise ValueError((v,P,y,b))
    return Fraction(y,b)

def crt(R,pr):
    q=1;z=0
    for a,p in zip(R,pr):
        u=(int(a)-z)%p;z+=q*(u*pow(q,-1,p)%p);q*=p
    return rec(z,q)

def coeff(V,d,p,exclude):
    R=np.zeros((8,8,8),dtype=np.int64)
    for i in range(d+1):
        for j in range(d+1-i):
            k=d-i-j
            if exclude and max(i,j,k)>=d:continue
            v=((V[i][:,0,:,None,None]*V[j][:,1,None,:,None])%p*V[k][:,2,None,None,:])%p
            R=(R+np.sum(v,axis=0))%p
    return R.reshape(512)

def solve(n,order,dirs,pc):
    W,C,K=chart(n);J=json.loads((D/'public_rank16_rational_exact_tangents.json').read_text());J=next(x for x in J if x['name']==n)
    data=[];pp=[];t0=time.monotonic()
    for p in PRIMES[:pc]:
        A=np.array([[mod(x,p) for x in c] for c in C],dtype=np.int64).T.copy();A0=A.copy();R=np.eye(512,dtype=np.int64)
        q,U,rows=eliminate(A,p,R)
        if q!=348 or U!=J['minor_cols']:continue
        pp.append(p);rs=[]
        for v in dirs:
            T=np.array([[[mod(x,p) for x in g] for g in t] for t in W],dtype=np.int64);V=[T]
            for d in range(1,order+1):
                Z=np.zeros(352,dtype=np.int64)
                if d==1:
                    for i,f in zip(v,J['free']):Z[f]=i%p
                b=coeff(V,d,p,True)
                x=(R@((-b-A0@Z)%p))%p
                if np.any(x[q:]):
                    print('MODULAR OBSTRUCTION',n,'prime',p,'direction',v,'order',d,flush=True);return
                Z[U]=x[:q];assert not np.any((A0@Z+b)%p)
                T=np.zeros((16,3,8),dtype=np.int64)
                for (j,m,k),x in zip(K,Z):T[j,m,k]=x
                V.append(T)
            rs.append(np.array([x.reshape(-1) for x in V]))
        data.append(rs);print(n,'formal modular directions',len(dirs),'prime',p,'order',order,'elapsed',round(time.monotonic()-t0,1),flush=True)
    assert len(pp)>=2
    pr=[]
    for j,v in enumerate(dirs):
        try:V=[[crt([d[j][k,t] for d in data],pp) for t in range(384)] for k in range(order+1)]
        except ValueError as e:
            print('rational reconstruction needs larger CRT',n,j,e,flush=True);continue
        from collections import Counter
        print(n,'reconstructed direction',v,'max numerator/denominator bits',max(q.numerator.bit_length() for r in V for q in r),max(q.denominator.bit_length() for r in V for q in r),flush=True)
        # Cross-validation at a fresh prime independently of all reconstruction primes.
        p=104729
        VV=[np.array([mod(x,p) for x in q],dtype=np.int64).reshape(16,3,8) for q in V]
        for i in range(1,order+1):assert not np.any(coeff(VV,i,p,False))
        pr.append({'direction':v,'series':[[str(x) for x in q] for q in V]})
    fname=D/(n+'_public_rank16_formal_curves_'+str(order)+'.json');fname.write_text(json.dumps({'order':order,'primes':pp,'directions':pr},separators=(',',':'))+'\n')
if __name__=='__main__':
    n=sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201';k=int(sys.argv[2]) if len(sys.argv)>2 else 16;p=int(sys.argv[3]) if len(sys.argv)>3 else 5
    dirs=[tuple(int(i==j) for i in range(4)) for j in range(4)]
    if len(sys.argv)>4:dirs=[tuple(map(int,x.split(','))) for x in sys.argv[4:]]
    solve(n,k,dirs,p)
