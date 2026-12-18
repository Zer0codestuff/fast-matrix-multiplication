#!/usr/bin/env python3
'''Formal curves on the minimal-support charts, fixing their four stationary public terms exactly.'''
from pathlib import Path
from fractions import Fraction
import sys,json,time,numpy as np
from residual_public_rank16_exact_tangents import chart,D
from residual_public_rank16_obstructions import eliminate,mod
from residual_public_rank16_formal_curves import PRIMES,coeff,crt

def main(n,o):
    W,C,K=chart(n);J=json.loads((D/'public_rank16_rational_exact_tangents.json').read_text());J=next(x for x in J if x['name']==n)
    Q=json.loads((D/'public_rank16_rational_local_tangent_support.json').read_text());H=next(q for q in Q if q['name']==n)['spaces']
    V=[[Fraction(x) for x in q] for q in J['exact_tangents']];ret=[];t0=time.monotonic()
    for z in H:
        A=z['changed_terms'];params=list(map(Fraction,z['parameters'][0]));ks=[i for i,(h,m,j) in enumerate(K) if h in A];K0=[K[i] for i in ks]
        vec=[sum(a*v[j] for a,v in zip(params,V)) for j in ks]
        pp=[];D0=[];done=True
        for p in PRIMES:
            R=np.eye(512,dtype=np.int64);J0=np.array([[mod(x,p) for x in C[i]] for i in ks],dtype=np.int64).T.copy();J=J0.copy()
            q,U,_=eliminate(J,p,R);ff=list(set(range(len(ks)))-set(U))
            if q!=len(ks)-1:continue
            free=ff[0];c0=mod(vec[free],p)
            if not c0:continue
            X=[np.array([[[mod(x,p) for x in v] for v in tt] for tt in W],dtype=np.int64)]
            for k in range(1,o+1):
                b=coeff(X,k,p,True);Z=np.zeros(len(ks),dtype=np.int64)
                if k==1:Z[free]=c0
                x=(R@((-b-J0@Z)%p))%p
                if np.any(x[q:]):
                    print('OBSTRUCTION restricted',n,z['parameters'][0],p,k,flush=True);done=False;break
                Z[U]=x[:q];assert not np.any((J0@Z+b)%p)
                T=np.zeros((16,3,8),dtype=np.int64)
                for (j,m,t),x in zip(K0,Z):T[j,m,t]=x
                X.append(T)
            if not done:break
            pp.append(p);D0.append(np.array([x.reshape(-1) for x in X]))
            print('restricted',n,'support',A,'prime',p,'order',o,'elapsed',round(time.monotonic()-t0,1),flush=True)
        if not done:continue
        try:R=[[crt([x[i,j] for x in D0],pp) for j in range(384)] for i in range(o+1)]
        except ValueError as e:
            print('CRT insufficient',n,A,str(e),flush=True);continue
        p=104729;X=[np.array([mod(x,p) for x in t],dtype=np.int64).reshape(16,3,8) for t in R]
        assert all(not np.any(coeff(X,i,p,False)) for i in range(1,o+1))
        print('RECONSTRUCTED',n,'support',A,'order',o,'max denom bits',max(q.denominator.bit_length() for v in R for q in v),flush=True)
        ret.append({'direction':z['parameters'][0],'fixed_terms':sorted(set(range(16))-set(A)),'series':[[str(x) for x in z] for z in R]})
    (D/(n+'_public_rank16_formal_curves_'+str(o)+'.json')).write_text(json.dumps({'order':o,'directions':ret},separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',int(sys.argv[2]) if len(sys.argv)>2 else 20)
