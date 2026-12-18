"""Audit E's sixth cut via D's inverse-mean-free construction down to d=6."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import json,sys,math
from collections import Counter
import sympy as sp
from audit_E_sum_bridge import Cut,S,T,E,D
def tagify(tag):return (tag[0],tuple(tag[1]),tuple(tag[2]))
seed, _=S.get_seed()
C=json.load(open(E/'six-cut-symbolic-candidate-2-15-col.json'))
axis=int(C['cut'][0]);coord=tuple(C['original_symbolic']);mode=C['cut'][2]
assert axis==2 and coord==(1,5) and mode=='col'
for j,g in enumerate(seed,1):S.cuts.append(Cut(j,g))
U=Cut(6,[tagify(y) for y in C['pivot_tags']],axis,coord,mode);S.cuts.append(U)
def check_inverse(B,i):
    den=set();z=sp.Symbol('m')
    for Q,R in ((B,i),(i,B)):
        r=len(Q)
        assert all(S.dot(Q[x],[R[h][y] for h in range(r)])==int(x==y) for x,y in product(range(r),repeat=2))
    for L in B+i:
        for x in L:
            f=sp.Poly(x.denom.as_expr(),z,domain=sp.QQ).monic().as_expr()
            assert not any(a.is_Integer and a>=0 for a in sp.ground_roots(f,z))
            den.add(str(f))
    return sorted(den)
new_inv=[check_inverse(B,i) for B,i in zip(U.blocks,(U.SI,U.DI),strict=True)]
def types_for(t,j):
    vr=[x for x in t[1] if x>=6]
    def co(ax):
        ext=set(S.row_options(ax,5));ext|=set(product(range(2), range(6,13)))
        if ax==axis:ext.discard(coord)
        return ext
    def canon(xs):
        a={}
        return tuple((b,j if j<6 or j in vr else a.setdefault(j,6+len(vr)+len(a))) for b,j in xs)
    return {canon(pair) for pair in product(co(j),co((j+1)%3))}
prior={tagify(tag) for e in json.load(open(E/'five-cut-death-seed.json'))['stages'] for tag,_,_ in e}
brand=set()
check=0; cnt=Counter()
Q=[Counter(T.symbolic(t,d) for t in T.labels(d)) for d in range(6,15)]
for tag,ax,mul in C['candidate_deaths']:
    q=tagify(tag);assert q not in prior and q not in brand;brand.add(q)
    t=S.decode(q);k=sum(x>=6 for x in t[1]);assert k in (0,1)
    for i,rr in enumerate(Q): assert rr[q]==(1 if k==0 else i)
    assert Q[C['d']-6][q]==mul
    p=types_for(t,ax)
    assert all(S.co(6,ax,t,u,v)==0 for u,v in p)
    cnt[k]+=1;check+=len(p)
assert cnt=={0:15,1:2}
out=dict(domain='integer d>=6',shape='(2d-5,2d,2d-1)',normalized_shape='(2d-5,2d-1,2d)',
    rank_bound='R(2d)-41d-14',whole_cut_dies=dict(cnt),eliminates='15+2m=2d+3',
    independently_checked_coefficients=check,denominators=new_inv)
(D/'audit_E_six_sum_result.json').write_text(json.dumps(out,indent=2)+'\n')
print(out,flush=True)
