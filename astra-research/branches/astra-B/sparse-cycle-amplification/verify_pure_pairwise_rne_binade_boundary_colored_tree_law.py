#!/usr/bin/env python3
"""Exact parity tables and independent finite physical/Gaussian diagnostics."""
from collections import Counter
from fractions import Fraction as F
import json
from math import sqrt
from pathlib import Path
from random import Random

import numpy as np


def rn_fixed(n,d):
    q, r = divmod(n,d)
    return q + (2*r > d or (2*r == d and q % 2 == 1))


def code(name,label,pa,pb):
    if name == 'same':
        return F(pa != pb), F(0)
    if label == 'L':
        return F(pa), F(0)
    return F(1-pa,2), F(pa)


def modular_table():
    out = {}
    seen = 0
    for name,color,gs in [('same','U',(2,2)), ('mixed','L',(2,4)), ('mixed','U',(1,2))]:
        for pa in range(2):
            for pb in range(2):
                count = Counter()
                hi = {0: Counter(), 1: Counter()}
                sums = 0
                for a in range(pa,64,2):
                    for b in range(pb,64,2):
                        v = gs[0]*a + gs[1]*b
                        q = rn_fixed(v,4)
                        e = 4*q-v
                        count[v%4,q%2,e] += 1
                        hi[q%2][((q%16)//2,e)] += 1
                        sums += e
                        seen += 1
                n = sum(count.values())
                t,j = code(name,color,pa,pb)
                assert F(sum(k for (f,_,_),k in count.items() if f == 2),n) == t
                assert F(sum(k for (f,_,_),k in count.items() if f % 2),n) == j
                assert F(sum(k for (_,x,_),k in count.items() if x),n) == (1-t)/2
                assert F(sum(O[2]**2*k for O,k in count.items()),16*n) == t/4+j/16
                assert sums == 0
                for c in hi.values():
                    for e in range(-2,3):
                        assert len({c[k,e] for k in range(8)}) == 1
                out[f'{name},{color},{pa},{pb}'] = {
                    'prob_tie':str(t),'prob_quarter':str(j),
                    'odd':str((1-t)/2),'variance':str(t/4+j/16),
                    'tuple_counts':{','.join(map(str,k)): v for k,v in sorted(count.items())}}
    q=(F(1,4),F(3,8))
    def eval_class(a,b):
        t=a+b-2*a*b
        return (t/4,t/16,((1-a)/2)/4+a/16,a/16)
    vv = [eval_class(a,b) for a in q for b in q]
    mins,maxs=map(lambda f:[f(x) for x in zip(*vv)],(min,max))
    bounds = [sum(mins)/2,sum(maxs)/2]
    assert bounds == [F(15,128),F(143,1024)]
    return dict(rows=out,cases=seen,per_case=[list(map(str,z)) for z in [mins,maxs]],variance_bound=list(map(str,bounds)))


def gaussian(tau,H=11,rep=12,B=256, seed=706601):
    rng=np.random.default_rng(seed)
    sums=np.zeros((rep,3))
    for repi in range(rep):
        G=rng.standard_normal(size=(B,1<<H))
        q=np.full_like(G,.5)
        U=(G+tau*2.0**(-H/2)>0)
        vals=np.zeros((B,))
        rs=[]
        for d in reversed(range(H)):
            G=(G[:,::2]+G[:,1::2])/sqrt(2)
            a,b=q[:,::2],q[:,1::2]
            A,B_=U[:,::2],U[:,1::2]
            U=(G+tau*2.0**(-d/2)>0)
            same=(A==B_)
            assert np.all(U[same]==A[same])
            low=np.where(A,b,a)
            T=np.where(same,a+b-2*a*b,np.where(U,(1-low)/2,low))
            J=np.where(~same&U,low,0)
            q=(1-T)/2
            V=np.where(U,1,.25)*(T/4+J/16)
            vals+=2.0**(-2*d)*np.sum(V,axis=1)
            if d==0: rs=[float(np.mean(U)),float(np.mean(V))]
        sums[repi]=[np.mean(vals),*rs]
    avg=sums.mean(axis=0)
    if tau==0:
        assert F(15,128)<avg[0]<F(143,1024)
    return dict(tau=tau,depth=H,trials=rep*B,estimated_variance=float(avg[0]),
                between_batch_se=float(sums[:,0].std(ddof=1)/sqrt(rep)),
                root_upper=float(avg[1]),root_direct_mean_square=float(avg[2]))


def draw_physical(tau,w,p,rep,seed):
    # Big ints: exact even when proof-level p >=128 log2(w)+1.
    rng=Random(seed)
    H=1<<(p-1)
    lo_x,hi_x=H,3*H//2
    μx=F(lo_x+hi_x-1,2*H)
    v=lambda a,b:F((b-a)**2-1,12*H*H)
    mulim=2
    sx2=F(1,48)
    sy2=F(4,75)
    sigma=float(sx2*sy2+sx2*F(8,5)**2+sy2*F(5,4)**2)**.5
    # Float only for the endpoint: actual stored operand law and target offset
    # are recomputed by exact integer/rational arithmetic below.
    lower_est=(2*(mulim+tau*sigma/sqrt(w))/float(μx)-2)
    lo_y,hi_y=round(lower_est*H),2*H
    μy=F(lo_y+hi_y-1,2*H)
    sig=sqrt(float(v(lo_x,hi_x)*v(lo_y,hi_y)+v(lo_x,hi_x)*μy**2+v(lo_y,hi_y)*μx**2))
    t=(float(μx*μy)-2)*sqrt(w)/sig
    def rn(a):
        e=max(0,a.bit_length()-p)
        return rn_fixed(a,1<<e)<<e
    es=[]
    col=Counter()
    for _ in range(rep):
        raw=[rng.randrange(lo_x,hi_x)*rng.randrange(lo_y,hi_y) for _ in range(w)]
        exact=sum(raw)
        S=[rn(z) for z in raw]
        m=2
        while len(S)>1:
            S=[rn(a+b) for a,b in zip(S[::2],S[1::2])]
            m*=2
        es.append((S[0]-exact)/(2*w*H))
        col[exact>=2*w*H*H]+=1
    a=np.asarray(es)
    return dict(w=w,p=p,tx=t,trials=rep,products=w*rep,mean=float(a.mean()),
           variance=float(a.var(ddof=1)),root_upper=col[True]/rep,proof_precision=(p-1>=128*(w.bit_length()-1)))


def main():
    out=dict(exact=modular_table(),gaussian=[gaussian(t) for t in [-2,0,2]],
       actual=[draw_physical(t,64,769,1200,88042+i) for i,t in enumerate([-2,0,2])]+
              [draw_physical(t,1024,19,600,86001+i) for i,t in enumerate([-2,0,2])])
    p=Path(__file__).with_suffix('.json')
    p.write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:v if k!='exact' else {u:z for u,z in v.items() if u!='rows'} for k,v in out.items()},indent=2))

if __name__=='__main__':
    main()
