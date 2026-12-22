#!/usr/bin/env python3
"""Exploratory: exact pair compression on two dyadic levels of F590 masks."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Q
import contextlib,io,json
with contextlib.redirect_stdout(io.StringIO()):
 from F589_verify_natural_mask_separation import classic,cl,st,Mat,state_of,mask,D,supports,realize,data
from math import sqrt
p=Path(__file__).parent

def factor_join(x,y,q,d):
    vals=[0]*16
    for b0,b1 in product(range(4),repeat=2):
        hit0=(d>>b0)&1;hit1=(d>>b1)&1
        if q and hit0 or hit0 and hit1:continue
        i0,j0=divmod(b0,2);i1,j1=divmod(b1,2)
        vals[4*(2*i0+i1)+2*j0+j1]=x[b0]*y[b1]
    return tuple(vals)
def twolvl(outer,childs,q):
    ans=[]
    for r in outer:
        h=state_of(q,tuple(mask(f) for f in r))
        if h is None:continue
        for s in childs[h]:
            vals=tuple(factor_join(a,b,q>>(2-i)&1,D[i]) for i,(a,b) in enumerate(zip(r,s)))
            if all(any(v) for v in vals):ans.append(vals)
    return ans
def tail(term):
    t=0
    for h,v in enumerate(term):
        f=all(D[h]>>(2*((i//4)&1)+(i%4&1))&1 for i,c in enumerate(v) if c)
        t|=int(f)<<(2-h)
    return t
def cost(terms):
    h=[0]*4
    for t in terms:h[tail(t).bit_count()]+=1
    return (Q(h[0])+Q(2,5)*h[2]+Q(4,5)*h[3],Q(h[1],3)+Q(h[2],15)-Q(h[3],5))
def v(x):return float(x[0])+sqrt(6)*float(x[1])
def dsub(x,y,c):
    for k,b in y.items():
        t=x.get(k,0)-c*b
        if t:x[k]=t
        elif k in x: del x[k]
def relations(terms,i,j):
    masters={}; rels=[]
    for r,term in enumerate(terms):
        col={16*a+b:u*v for a,u in enumerate(term[i]) if u for b,v in enumerate(term[j]) if v}
        vec={r:Q(1)}
        while col:
            k=min(col);s=col[k]
            if k not in masters:
                masters[k]=({a:Q(x)/s for a,x in col.items()},{a:Q(x)/s for a,x in vec.items()})
                break
            c,w=masters[k]
            dsub(col,c,s);dsub(vec,w,s)
        else:rels.append(vec)
    return rels
def kill(terms,r,piv,axis):
    out=[]
    for i,term in enumerate(terms):
        if i==piv:continue
        if i not in r:out.append(term);continue
        z=r[i]/r[piv]
        upd=tuple(a-z*b for a,b in zip(term[axis],terms[piv][axis]))
        if any(upd):out.append(tuple(upd if k==axis else F for k,F in enumerate(term)))
    return out
def one_pass(ts):
    best=ts;ledger=[]
    for i,j in combinations(range(3),2):
        rs=relations(ts,i,j)
        ledger.append(len(rs))
        for r in rs:
            for k in r:
                cand=kill(ts,r,k,3-i-j)
                if v(cost(cand))<v(cost(best))-1e-10:best=cand
    return best,ledger
caps=[st if q==0 else cl for q in range(8)]
out=[]
for q in range(8):
 t=twolvl(caps[q],caps,q)
 tt,ledger=one_pass(t)
 out.append({'q':q,'length':len(t),'cost':[str(x) for x in cost(t)],'deps':ledger,
             'after_length':len(tt),'after_cost':[str(x) for x in cost(tt)],'gain':v(cost(t))-v(cost(tt))})
print(json.dumps(out,indent=2))
(p/'F591_TWO_LEVEL_BASE_WEIGHTS.json').write_text(json.dumps(out,indent=1)+'\n')
