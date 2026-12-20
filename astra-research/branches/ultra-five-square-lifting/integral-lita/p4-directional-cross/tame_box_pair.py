#!/usr/bin/env python3
"""Volumetric/short-face rebalancing with validated multi-path literal boxes."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import hashlib,json
from pathlib import Path
import certify_spectral_four as four
import certify_type_spectral as core
from certify_square_cross import volume
from certify_type_spectral import add,sub,mul,inv,pow_bounds,exp_bounds,I,logi,log_bounds,out
P=Path(__file__);R=P.parent

def profiles(e,C):
    t=e/3; b=e-2; a=(e-1)/2
    ex=((t,)*3,(b,1,1),(a,1,a),(a,a,1));es=Counter(C)
    return [volume(es,g)for g in ex]

def pairs():
    for tag in ('k23-boxes.json','k4-spectral-boxes.json'):
        for z in json.loads((R/tag).read_bytes()):
            k=z['k'];T=tuple(z['p'])
            if T!=(0,)*k:continue
            X=z['boxes'];C=core.cert_boxes(T,X)
            if k==4 and z['want'] not in ([0,0,1,1],[.1456,0,0,.8544],[.12,.01,0,.87]):continue
            yield tag,k,z['want'],C

def certificate_pair(e,k,C,theta=Q(0)):
    t=e/3;b=e-2; a=(e-1)/2
    A=[(1,2**j,2**(k-j))for j in range(k+1)for _ in range(__import__('math').comb(k,j))]
    E=profiles(e,A);B=profiles(e,C)
    def prices(u):
        g=(u*t+(1-u)*b,u*t+1-u,u*t+1-u)
        return volume(Counter(A),g),volume(Counter(C),g)
    l,h=Q(0),Q(1)
    for _ in range(24):
        u=(l+h)/2;Ew,Bw=prices(u)
        if Ew[0]>Bw[1]:l=u
        elif Bw[0]>Ew[1]:h=u
        else:break
    u=(l+h)/2;Ew,Bw=prices(u);G=max(Ew[1],Bw[1]);q=core.logr(G)[1]/k
    ca=pow_bounds(2,I(-k*(1-u)*theta));cb=pow_bounds(2,I(k*u*theta))
    sa=mul(I(G),ca)[0];sb=mul(I(G),cb)[0]
    if E[1][0]<B[1][0]:return None
    if not (E[0][1]<sa and B[1][1]<sb):return None
    C0=1+max(max(E[0][1],B[0][1])/(sa-E[0][1]),max(E[1][1],B[1][1])/(sb-B[1][1]))
    if C0>2**16:return None
    la=mul(I(-(1-u)*theta),log_bounds(2))[1];lb=mul(I(u*theta),log_bounds(2))[1]
    longs=[max(E[i][1],B[i][1])for i in (2,3)]
    V=(q+la,q+lb,*(core.logr(z)[1]/k for z in longs))
    return V,dict(k=k,u=str(u),theta=str(theta),G=str(G),constant=str(C0),V=list(map(str,V)))

DATA=[]
def funcs(e):
    global DATA
    A,s=four.funcs(e);DATA=[]
    for tag,k,w,C in pairs():
        for theta in (Q(0),Q(1,50),Q(-1,50)):
            Z=certificate_pair(e,k,C,theta)
            if Z is None:continue
            V,D=Z
            if V not in A[0]:A[0].append(V);DATA.append(dict(source=tag,want=w,**D))
            V=(V[0],V[1],V[3],V[2])
            if V not in A[0]:A[0].append(V)
    return A,[s,hashlib.sha256(P.read_bytes()).hexdigest()]

if __name__=='__main__':
    import sys
    core.funcs=funcs
    p=(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
    if '--scout' in sys.argv:
        from math import prod,exp
        from scipy.optimize import minimize
        import numpy as np
        s,r,c,e=p;F,_=funcs(Q(e));F=[np.array(K,dtype=float)for K in F]
        def f(y):return r-12*c+c*sum(exp(min(V@y))for V in F)
        y=np.array([.75,.25,0,0]);best=None
        for yh in (y,*np.eye(4)):
            z=minimize(lambda y: -f(y),yh,method='SLSQP',bounds=[(0,1)]*4,constraints=[dict(type='eq',fun=lambda y:sum(y)-1)],options={'ftol':1e-10})
            if best is None or z.fun<best.fun:best=z
        print('max deficit',-best.fun-s**float(e),'y',best.x.tolist(), 'option count',len(F[0]))
        for d in DATA:print(d['source'],d['want'],d['theta'],*[round(exp(float(Q(x))),8)for x in d['V']])
    else:
        X=core.certificate(*p);X.update(tame_pairs=DATA,rounded_constant_bound='exp(100)');print(json.dumps(X,sort_keys=True),flush=True)
