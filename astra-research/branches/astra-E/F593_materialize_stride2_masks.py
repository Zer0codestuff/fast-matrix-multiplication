#!/usr/bin/env python3
"""Physical exact 4x4 sheared-prefix stencils for the F590 natural mask."""
from fractions import Fraction as Q
from itertools import product, permutations
from pathlib import Path
import contextlib,io,json
with contextlib.redirect_stdout(io.StringIO()):
 from F589_verify_natural_mask_separation import classic,cl,st,mask,D,supports,realize,data
 from F591_scout_two_level_weighted_masks import twolvl,tail,cost,v
p=Path(__file__).parent
Ps=list(permutations(range(4)))

def make(tid):
    if tid==0:return sorted(classic,key=lambda r:tuple(map(mask,r)))
    temp,cfg=data['patterns'][tid-1]
    rr=sorted(realize(cfg),key=lambda r:tuple(map(mask,r)))
    assert supports(rr)==tuple(tuple(r) for r in temp)
    return rr

def combine_leg(x,y,q,d,P,T):
    vals=[0]*16
    for b0,b1 in product(range(4),repeat=2):
        i=P[2*(b0>>1)+(b1>>1)];j=T[2*(b0&1)+(b1&1)]
        hit0=(d>>(2*(i>>1)+(j>>1)))&1
        hit1=(d>>(2*(i&1)+(j&1)))&1
        if hit0 and (q or hit1):continue
        vals[4*i+j]=x[b0]*y[b1]
    return tuple(vals)

def physical(q,ids,outer,childs):
    P,T,Z=map(Ps.__getitem__,ids)
    ans=[]
    for r,child in zip(make(outer),childs):
        for s in make(child):
            vals=tuple(combine_leg(a,b,(q>>(2-i))&1,D[i],X,Y)
                       for i,(a,b,(X,Y)) in enumerate(zip(r,s,((P,T),(T,Z),(Z,P)))))
            if all(any(v) for v in vals):ans.append(vals)
    return ans
cfg={
    0:((5,5,5),1,(0,12,12,12,12,12,12)),
    1:((0,4,0),0,(0,0,11,11,0,0,11,0)),
    2:((4,0,0),0,(0,0,0,0,1,1,0,1)),
    4:((0,0,4),0,(0,0,0,4,0,4,0,4)),
}
fixed=[st if q==0 else cl for q in range(8)]
rows=[];terms_all=[]
for q in range(8):
    terms=physical(q,*cfg[q]) if q in cfg else twolvl(fixed[q],fixed,q)
    terms_all.append(terms)
    tails=[tail(t) for t in terms]
    rho_row=[tails.count(f) for f in range(8)]
    def allow(f,h):
        i,j=divmod(f,4)
        hit0=(D[h]>>(2*(i>>1)+(j>>1)))&1
        hit1=(D[h]>>(2*(i&1)+(j&1)))&1
        return not(hit0 and ((q>>(2-h)&1) or hit1))
    pos=0
    for a,b,c in product(range(16),repeat=3):
        ii,k=divmod(a,4);l,j=divmod(b,4);jj,i=divmod(c,4)
        expected=int(ii==i and k==l and j==jj and allow(a,0) and allow(b,1) and allow(c,2))
        value=sum(A[a]*B[b]*C[c] for A,B,C in terms)
        assert value==expected,(q,a,b,c,expected,value)
        pos+=expected
    wcost=cost(terms)
    rows.append({'q':q,'M':rho_row,'terms':len(terms),'weighted_qsqrt6':[str(a) for a in wcost],
                 'weighted_estimate':v(wcost),'Brent_eq':4096,'target_monomials':pos,
                 'prescription':cfg.get(q,'two ordinary levels of F590')})
print(json.dumps(rows,indent=2))
(p/'F593_STRIDE2_EXACT_ALL_PHASES.json').write_text(json.dumps(rows,indent=1)+'\n')
def pack(term):
    return [ [[i,str(x)] for i,x in enumerate(v) if x] for v in term]
(p/'F593_HYBRID_STRIDE2_FMMQ.json').write_text(json.dumps({'order':'trace row-major indexed 0..15','phases':[[pack(t) for t in terms] for terms in terms_all]},separators=(',',':'))+'\n')
