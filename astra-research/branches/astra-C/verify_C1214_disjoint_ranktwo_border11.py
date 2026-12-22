#!/usr/bin/env python3
"""Exact formal coefficient replay of 11 products for the disjoint trace cuts."""
from fractions import Fraction
from itertools import product
import json
from pathlib import Path

class Field:
    def __init__(self, mode):
        self.mode=mode
    def add(self,x,y):
        return x ^ y if self.mode == "F4" else x+y
    def neg(self,x):
        return x if self.mode == "F4" else -x
    def mul(self,x,y):
        if self.mode != "F4": return x*y
        aa=(x&1)*(y&1)
        bb=(x>>1)*(y>>1)
        cc=((x&1)*(y>>1)) ^ ((x>>1)*(y&1))
        return (aa^bb) | ((cc^bb)<<1)

def verify(mode):
    F=Field(mode)
    def sumf(*xs):
        y=0
        for x in xs: y=F.add(y,x)
        return y
    def add(a,b):
        r=dict(a)
        for k,v in b.items(): r[k]=F.add(r.get(k,0),v)
        return {k:v for k,v in r.items() if v}
    def mult(a,c):
        return {k:F.mul(v,c) for k,v in a.items() if F.mul(v,c)}
    def sub(a,b):
        return add(a,mult(b,F.neg(1)))
    def shift(a,e):
        return {(i,j,p+e):v for (i,j,p),v in a.items()}
    coords=[list(product(range(2),repeat=2)),
            [q for q in product(range(2),range(4)) if q!=(1,1)],
            [q for q in product(range(2),range(4)) if q!=(1,3)]]
    def var(leg,i,j):
        if leg==1 and (i,j)==(1,1): return {(0,0,0):F.neg(1)}
        if leg==2 and (i,j)==(1,3): return {(0,2,0):F.neg(1)}
        return {(i,j,0):1}
    A,B,C=[lambda i,j,l=l:var(l,i,j) for l in range(3)]
    x,y,z,d=A(0,0),A(0,1),A(1,0),A(1,1)
    al,be,ga=B(0,0),B(0,1),B(1,0)
    f,g,h,k=C(0,0),C(0,1),C(1,0),C(1,1)
    s=add(be,ga)
    if mode=="F4":
        s=add(s,al)
        eight_half=[]
        for lam in [2,3]:
            mu=F.add(lam,1)
            assert F.mul(lam,mu)==1
            eight_half.extend([
                (add(mult(x,lam),y),add(al,mult(ga,mu)),add(f,mult(g,lam))),
                (add(z,mult(d,lam)),add(al,mult(be,mu)),add(k,mult(h,lam))),
            ])
    else:
        H=Fraction(1,2)
        eight_half=[
            (mult(add(x,y),H),add(al,ga),sub(f,g)),
            (mult(sub(x,y),H),sub(al,ga),add(f,g)),
            (mult(sub(z,d),H),add(al,be),add(h,k)),
            (mult(add(z,d),H),sub(al,be),sub(h,k)),
        ]
    def mirror(a,b,c):
        return ({(j,i,p):v for (i,j,p),v in a.items()},
                {(i,j+2,p):v for (i,j,p),v in c.items()},
                {(i,j+2,p):v for (i,j,p),v in b.items()})
    fixed=eight_half+[mirror(*triple) for triple in eight_half]
    _,_,t=mirror(x,s,g)
    u,v=B(0,3),B(1,2)
    clustered=[
        (shift(x,-1),add(s,shift(u,1)),add(t,shift(g,1))),
        (shift(d,-1),add(s,shift(v,1)),add(t,shift(h,1))),
        (shift(mult(add(x,d),F.neg(1)),-1),s,t),
    ]
    tape=fixed+clustered
    target=[(A(i,j),B(j,l),C(i,l)) for i,j,l in product(range(2),range(2),range(4))]
    error=[(shift(x,1),u,g),(shift(d,1),v,h)]
    def expand(mults):
        out={}
        for aa,bb,cc in mults:
            for (i,j,p),a in aa.items():
                for (j2,l,q),b in bb.items():
                    for (i2,l2,r),c in cc.items():
                        key=((i,j),(j2,l),(i2,l2),p+q+r)
                        assert all(key[u] in coords[u] for u in range(3))
                        out[key]=sumf(out.get(key,0),F.mul(F.mul(a,b),c))
        return {k:v for k,v in out.items() if v}
    old=[];sat=[]
    for a,c in [(x,g),(d,h)]:
        sat.append((a,s,c))
        sat.append(mirror(a,s,c))
    assert expand(fixed+sat)==expand(target)
    aa=expand(tape); tt=expand(target+error)
    for i,j,k,e in product(*coords,[-1,0,1]):
        assert aa.get((i,j,k,e),0)==tt.get((i,j,k,e),0),(mode,i,j,k,e)
    assert aa==tt
    assert len(tape)==11
    return {"field":mode,"bidegrees":[len(k) for k in coords],
            "checked_slots":3*len(coords[0])*len(coords[1])*len(coords[2]),
            "nonzero_laurent_slots":{e:sum(k[-1]==e for k in tt) for e in [-1,0,1]},
            "rank_one_products":len(tape),
            "factor_tape":[[[list(e)+[str(v)] for e,v in a.items()] for a in t] for t in tape]}

if __name__=="__main__":
    sample=[verify("Q"),verify("F4")]
    name="C-FMM-1214-WIDTH4-TWO-RANKTWO-MASK-BORDER11-EXACT.json"
    Path(name).write_text(json.dumps(sample,indent=2)+"\n")
    for s in sample: print({k:v for k,v in s.items() if k!="factor_tape"})
