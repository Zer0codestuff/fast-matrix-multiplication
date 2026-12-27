#!/usr/bin/env python3
"""Exact rational physical-bank, signed projector and inverse controls."""
from fractions import Fraction as F
from itertools import product, combinations
import json

def z(m,n): return [[F(0) for _ in range(n)] for _ in range(m)]
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def diag(v): return [[F(a) if i==j else F(0) for j in range(len(v))] for i,a in enumerate(v)]
def tr(a): return list(map(list,zip(*a)))
def add(a,b): return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]
def scale(a,c): return [[c*x for x in r] for r in a]
def sub(a,b): return add(a,scale(b,-1))
def mm(a,b): return [[sum(x*y for x,y in zip(r,s)) for s in tr(b)] for r in a]
def mul(*a):
    w=a[0]
    for b in a[1:]: w=mm(w,b)
    return w
def f2(a): return sum(x*x for r in a for x in r)
def inv(a):
    n=len(a)
    w=[r+s for r,s in zip(a,eye(n))]
    for j in range(n):
        k=next(k for k in range(j,n) if w[k][j])
        w[k],w[j]=w[j],w[k]
        p=w[j][j];w[j]=[x/p for x in w[j]]
        for k in range(n):
            if k!=j:
                p=w[k][j]
                w[k]=[x-p*y for x,y in zip(w[k],w[j])]
    return [r[n:] for r in w]
def col(a,inds): return [[r[i] for i in inds] for r in a]
def stack(a,b): return a+b
def block(a,b):
    return [r+[F(0)]*len(b) for r in a]+[[F(0)]*len(a)+r for r in b]
def proj(v): return mul(v,inv(mm(tr(v),v)),tr(v))
def det(a):
    a=[r[:] for r in a]; w=F(1);n=len(a)
    for j in range(n):
        p=next((k for k in range(j,n) if a[k][j]),None)
        if p is None: return F(0)
        if p!=j:a[p],a[j]=a[j],a[p];w=-w
        q=a[j][j];w*=q
        for k in range(j+1,n):
            x=a[k][j]/q
            for i in range(j+1,n):a[k][i]-=x*a[j][i]
    return w
def psd(a):
    n=len(a)
    assert a==tr(a)
    return all(det([[a[i][j] for j in ix] for i in ix])>=0
        for k in range(1,n+1) for ix in combinations(range(n),k))
def giv(n,i,j,t):
    a=eye(n);c=(1-t*t)/(1+t*t);s=2*t/(1+t*t)
    a[i][i]=a[j][j]=c;a[i][j]=s;a[j][i]=-s
    return a
count={}
def check(label,cond):
    assert cond,label
    count[label]=count.get(label,0)+1
delta=F(1,100)
for spread,signs,mode in product([2,100,10**20,10**100],product([-1,1],repeat=4),['high','low']):
    l=diag([signs[0]*spread,signs[1]*spread*2])
    r=diag([F(signs[2],spread),F(signs[3],spread*2)])
    if mode=='low':l,r=r,l
    t=[[delta/3,-delta/5],[delta/5,delta/4]]
    if mode=='high': b=mul(r,t,inv(l))
    else:b=mul(inv(r),t,l)
    c=mul(r,b,inv(l)); dg=mul(l,tr(b),inv(r))
    check('weighted_corrected_graph_bounds',max(f2(b),f2(c),f2(dg))<=delta**2)
    if mode=='high':
        check('high_weighted_identity',dg==tr(t) and c==mul(r,r,t,inv(l),inv(l)))
    else:
        check('low_weighted_identity',c==t and dg==mul(l,l,tr(t),inv(r),inv(r)))
    h=block(l,r);hi=inv(h);p=proj(stack(eye(2),b));pstar=block(eye(2),z(2,2))
    formula=mul(stack(eye(2),c),inv(add(eye(2),mm(dg,c))),[x+y for x,y in zip(eye(2),dg)])
    check('weighted_projector_literal',mul(h,p,hi)==formula)
    check('orthogonal_projector_literal',p==tr(p) and mm(p,p)==p)
    check('weighted_and_ordinary_distances',max(f2(sub(p,pstar)),f2(sub(formula,pstar)))<9*delta**2)
    check('actual_relative_commutator',f2(sub(formula,p))<36*delta**2)

for spread,signs in product([4,100,10**20,10**100],product([-1,1],repeat=4)):
    vals=[signs[0]*spread,signs[1]*2,signs[2],F(signs[3],spread)]
    h=diag(vals);hi=inv(h);ab=diag([abs(x) for x in vals]);i=eye(4)
    t=F(1,10000)
    u=mul(giv(4,0,2,t),giv(4,1,3,2*t),giv(4,0,3,-t),giv(4,1,2,-t))
    check('actual_raw_orthonormal',mm(tr(u),u)==i)
    pp=proj(mm(h,col(u,[0])));pm=proj(mm(hi,col(u,[3])));p0=sub(sub(i,pp),pm)
    check('actual_corrected_banks_orthogonal',mm(pp,pm)==z(4,4))
    check('actual_middle_projector',p0==tr(p0) and mm(p0,p0)==p0)
    pin=add(add(mul(pp,h,pp),mul(pm,h,pm)),mul(p0,h,p0));e=sub(pin,h)
    rhs=z(4,4)
    for p in (pp,pm,p0):rhs=add(rhs,mm(p,sub(mm(h,p),mm(p,h))))
    check('actual_pinching_commutator',e==rhs)
    check('both_actual_relative_actions',max(f2(mm(e,hi)),f2(mm(hi,e)))<F(24,100)**2)
    invpin=inv(pin);ie=sub(invpin,hi);e0=F(24,100)
    check('both_inverse_relative_actions',max(f2(mm(ie,h)),f2(mm(h,ie)))<(e0/(1-e0))**2)
    check('relative_signed_order_forms',psd(add(scale(ab,e0),e)) and psd(sub(scale(ab,e0),e)))
    check('relative_squared_order_forms',psd(sub(mm(pin,pin),scale(mm(h,h),(1-e0)**2))) and psd(sub(scale(mm(h,h),(1+e0)**2),mm(pin,pin))))
    mh=mul(p0,h,p0);mh2=mm(mh,mh)
    check('middle_lower_actual_full_form',psd(sub(mh2,scale(p0,F(1,4)))))
    check('middle_upper_actual_full_form',psd(sub(scale(p0,16),mh2)))
    # Rotate physical coordinates before multiplying by diagonal complex phases.
    v=mul(giv(4,0,3,F(1,3)),giv(4,1,2,F(2,5)))
    hp=mul(v,h,tr(v));pph=mul(v,pin,tr(v))
    # Realification of complex Hermitian D hp D* with D=diag(1,i,1,i).
    def phase_realify(a):
        n=len(a);real=z(n,n);imag=z(n,n)
        for ii,jj in product(range(n),repeat=2):
            q=(ii%2-jj%2)%4
            if q==0:real[ii][jj]=a[ii][jj]
            elif q==1:imag[ii][jj]=a[ii][jj]
            elif q==2:real[ii][jj]=-a[ii][jj]
            else:imag[ii][jj]=-a[ii][jj]
        return [r+s for r,s in zip(real,scale(imag,-1))]+[r+s for r,s in zip(imag,real)]
    hc=phase_realify(hp);bc=phase_realify(pph);hic=inv(hc)
    check('actual_nonreal_hermitian_realification',hc==tr(hc) and bc==tr(bc) and any(hc[ii][jj] for ii in range(4) for jj in range(4,8)))
    check('complex_relative_action_literal',f2(mm(sub(bc,hc),hic))==2*f2(mm(e,hi)))
    check('complex_inverse_action_literal',f2(mm(sub(inv(bc),hic),hc))==2*f2(mm(ie,h)))

print(json.dumps({'arithmetic':'exact fractions, real and complex-realification','checks':count,'total':sum(count.values())},sort_keys=True,indent=2))
