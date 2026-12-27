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
def pin(a,groups):
    return [[x if groups[i]==groups[j] else F(0) for j,x in enumerate(r)] for i,r in enumerate(a)]
def cvec(v): return [[x] for x in v]
def inner(a,b): return mm(tr(a),b)[0][0]
def gram(a):return mm(tr(a),a)
def hg(n,a,b):return mul(a,b,tr(a))
for h,signs in product([4,100,10**18,10**90],product([-1,1],repeat=4)):
    s=diag([h,h,F(1,h),F(1,h)]);si=inv(s)
    a=diag([signs[0]*h,signs[1]*h*F(5,4),F(signs[2],h),F(5*signs[3],4*h)])
    o=mul(giv(4,0,1,F(1,3)),giv(4,2,3,F(2,5)))
    h0=mul(o,a,tr(o))
    # A true split; the raw bank has scaled columns and tapered cross leakage.
    eta=F(1,10000)
    p=eta/h**4
    q=mul(giv(4,0,2,p),giv(4,1,3,p),giv(4,0,3,-p),giv(4,1,2,-p),giv(4,0,1,eta),giv(4,2,3,-eta))
    raw=mm(q,diag([1,F(3,2),2,F(5,4)]))
    check('actual_raw_orthogonal_metric',gram(raw)==diag([1,F(9,4),4,F(25,16)]))
    v=sub(q,eye(4));e=F(1,100)
    check('weighted_taper_bank',f2(v)<=e**2 and f2(mul(s,v,si))<=e**2)
    h1=mul(tr(q),h0,q);p1=pin(h1,[0,0,1,1]);h0i=inv(h0);h1i=inv(h1)
    check('actual_signed_product_expansion',mm(sub(h1,h0),h0i)==add(add(tr(v),mul(h0,v,h0i)),mul(tr(v),h0,v,h0i)))
    check('full_weighted_form_perturbation',f2(mm(sub(h1,h0),h0i))<16*e**2)
    check('pinching_weighted_form_contraction',mm(sub(p1,h0),h0i)==pin(mm(sub(h1,h0),h0i),[0,0,1,1]))
    check('actual_pinch_relative_both',max(f2(mm(sub(p1,h1),h1i)),f2(mm(h1i,sub(p1,h1))))<(8*e/(1-4*e))**2)
    for ids,ss in [([0,1],F(h)),([2,3],F(1,h))]:
        a1=[[p1[i][j] for j in ids] for i in ids];a2=mm(a1,a1)
        check('actual_signed_group_min_max',psd(sub(a2,scale(eye(2),ss**2/4))) and psd(sub(scale(eye(2),4*ss**2),a2)))
        g=diag([gram(raw)[i][i] for i in ids]);d=diag([F(1) if i==0 else F(3,2) if i==1 else F(2) if i==2 else F(5,4) for i in ids])
        m=mul(d,a1,d);alpha=max(abs(x) for r in m for x in r)
        check('literal_rational_entry_scale',ss/8<=alpha<=8*ss)
        check('normalized_signed_minimum',psd(sub(a2,scale(eye(2),alpha**2/256))))
        check('normalized_signed_maximum',psd(sub(scale(eye(2),144*alpha**2),a2)))
# Rational metric rotation on actual indefinite forms; exact target and nearby short parameter.
def rot(rho,w):
    den=1+rho*w*w
    return [[(1-rho*w*w)/den,-2*rho*w/den],[2*w/den,(1-rho*w*w)/den]]
for gi,gj,signs,w in product([F(1),F(9,4),F(4)],[F(1),F(25,16),F(4)],product([-1,1],repeat=2),[F(-1,4),F(-1,16),F(1,32),F(1,3)]):
    g=diag([gi,gj]);rho=gj/gi;j=rot(rho,w);ji=inv(j)
    check('exact_metric_rotation',mul(tr(j),g,j)==g)
    target=diag([gi*signs[0],gj*signs[1]*F(2)])
    original=mul(tr(ji),target,ji)
    check('signed_actual_rotation_diagonal',mul(tr(j),original,j)==target)
    jp=rot(rho,w+F(1,2**24));p=mul(tr(jp),original,jp)
    check('short_metric_rotation_exact',mul(tr(jp),g,jp)==g)
    check('short_rotation_offdiagonal_reduction',p[1][0]**2 < original[1][0]**2/4)
    check('signed_rotation_inertia_det',det(p)==det(original))
# Actual rectangular rank-three matrix with extreme singular scales and nontrivial exact raw banks.
for spread,signs in product([4,100,10**20,10**80],product([-1,1],repeat=3)):
    v=mul(giv(4,0,3,F(1,3)),giv(4,1,2,F(2,5)),giv(4,0,1,F(1,6)))
    u=mul(giv(5,0,4,F(1,3)),giv(5,1,3,F(2,5)),giv(5,0,2,F(1,6)))
    v=col(v,[0,1,2]);u=col(u,[0,1,2])
    s=diag([F(spread),F(1),F(1,spread)])
    t=[[F(1),F(signs[0],1000),F(signs[1],2000)],[F(0),F(1001,1000),F(signs[2],1000)],[F(0),F(0),F(999,1000)]]
    td=diag([t[j][j] for j in range(3)])
    a=mul(u,t,s,tr(v));av=mul(v,inv(s),inv(t),tr(u))
    qr=mm(v,diag([1,F(3,2),2]));c=mm(a,qr);qb=[];b=z(5,4);bi=z(4,5)
    vals=[]
    for j in range(3):
        qj=col(qr,[j]);cj=col(c,[j]);gj=inner(qj,qj)
        uj=cj if j==0 else mm(sub(eye(5),proj(col(c,list(range(j))))),cj)
        hj=inner(uj,uj)
        check('literal_raw_prefix_residual',inner(uj,cj)==hj and hj>0)
        check('actual_raw_left_orthogonal',all(inner(uj,uk)==0 for uk in qb))
        qb.append(uj)
        check('actual_positive_beta',inner(uj,cj)/(hj*gj)==1/gj)
        b=add(b,scale(mm(uj,tr(qj)),1/gj))
        bi=add(bi,scale(mm(qj,tr(uj)),1/hj))
        vals.append(inner(cj,cj)/gj)
        check('literal_signed_diagonal_svd_square',hj/gj==(td[j][j]*s[j][j])**2)
    check('exact_sorted_right_rayleigh',all(vals[i]>=vals[i+1] for i in range(2)))
    check('actual_rational_rectangular_svd',b==mul(u,td,s,tr(v)))
    check('actual_rational_rectangular_pseudoinverse',bi==mul(v,inv(s),inv(td),tr(u)))
    check('physical_kernel_equality',mm(a,av)==mm(b,bi) and mm(av,a)==mm(bi,b))
    er=sub(a,b);ee=F(1,100)
    check('actual_rectangular_relative_actions',max(f2(mm(er,av)),f2(mm(av,er)))<ee**2)
    ei=sub(av,bi)
    check('actual_rectangular_inverse_actions',max(f2(mm(ei,a)),f2(mm(a,ei)))<(ee/(1-ee))**2)
    for h1,h2 in [(gram(a),gram(b)),(mm(a,tr(a)),mm(b,tr(b)))]:
        check('actual_rectangular_gram_relative_forms',psd(sub(h2,scale(h1,(1-ee)**2))) and psd(sub(scale(h1,(1+ee)**2),h2)))
print(json.dumps({'arithmetic':'exact fractions, literal signed physical forms and rational rectangular banks','checks':count,'total':sum(count.values())},sort_keys=True,indent=2))
