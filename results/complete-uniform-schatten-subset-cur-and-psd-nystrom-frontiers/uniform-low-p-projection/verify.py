from fractions import Fraction as F
from math import comb, factorial
import random,json
from pathlib import Path
C={}
def check(k,x):
    assert x,k
    C[k]=C.get(k,0)+1
def mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def norm(a):
    while len(a)>1 and not a[-1]:a.pop()
    return a
def der(a,j=1):
    for _ in range(j):a=[(i+1)*v for i,v in enumerate(a[1:])] or [F(0)]
    return a
def ev(a,x):
    v=F(0)
    for c in reversed(a):v=v*x+c
    return v
def divrem(a,b):
    a=norm(a[:]);b=norm(b[:])
    while len(a)>=len(b) and any(a):
        k=len(a)-len(b);q=a[-1]/b[-1]
        for j,v in enumerate(b):a[k+j]-=q*v
        norm(a)
    return a
def sturm(a):
    g=[a,der(a)]
    while any(g[-1]):
        t=divrem(g[-2],g[-1])
        if not any(t):break
        g.append([-x for x in t])
    return g
def changes(g,t):
    v=[(x>0)-(x<0) for p in g if (x:=ev(p,t))]
    return sum(a!=b for a,b in zip(v,v[1:]))
def brackets(a):
    # reciprocal negative roots of a with constant >0: x^d a(-1/x).
    d=len(a)-1;b=[a[d-i]*(-1)**(d-i) for i in range(d+1)]
    g=sturm(b);lo=F(0);hi=1+abs(a[1]/a[0])
    c0=changes(g,lo);c1=changes(g,hi)
    check('sturm_positive_roots',c0-c1==d)
    todo=[(lo,hi,c0,c1)];out=[]
    while todo:
        l,u,cl,cu=todo.pop()
        if cl==cu:continue
        if cl-cu==1 and u-l<F(1,2**55):
            out.append((l,u));continue
        t=(l+u)/2
        # Avoid exact root cuts to give open intervals bounding every root.
        for j in range(3,30):
            if ev(b,t):break
            t=l+(u-l)/j
        assert ev(b,t)
        cm=changes(g,t)
        todo.extend([(l,t,cl,cm),(t,u,cm,cu)])
    return sorted(out,reverse=True)
def eprod(a):
    p=[F(1)]
    for v in a:p=mul(p,[F(1),v])
    return p
rng=random.Random(1835)
for case in range(64):
    s=rng.randrange(3,10);r=rng.randrange(1,5)
    a=[F(rng.randrange(0,20),rng.randrange(1,8)) for i in range(s)]
    a=[x for x in a if x>0]
    if len(a)<2:continue
    f=eprod(a)
    for ell in range(1,len(a)):
        m=r+ell;g=[F(comb(m+j,m))*f[ell+j]/f[ell] for j in range(len(f)-ell)]
        gf=der([F(0)]*r+f,m)
        check('exact_leibniz_polynomial',g==[x/(factorial(m)*f[ell]) for x in gf])
        fbank=[der(f,j) for j in range(ell+1)]
        T=[p[1]/p[0] for p in fbank];Tb=T[-1]
        check('reciprocal_trace_decreases',all(T[i]>=T[i+1] for i in range(ell)))
        for t in (F(0),F(1,128),F(1,9),F(1),F(7),F(128)):
            fe=fbank[-1];g0=ev(fe,t)/fe[0]
            vals=sum(F(comb(r,i)*factorial(ell),factorial(ell+i))*t**i*ev(der(fe,i),t)/ev(fe,t) for i in range(r+1))
            check('literal_leibniz_evaluation',ev(g,t)/g0==vals)
            check('leading_amplification',vals<=(1+t*Tb/(ell+1))**r)
            for j in range(ell):
                u,v=fbank[j:j+2]
                ratio=ev(u,t)*v[0]/(u[0]*ev(v,t))
                check('literal_one_derivative_loss',ratio==T[j]*ev(u,t)/ev(der(u),t))
                check('exact_normalized_log_loss',ratio>=1+t*Tb/s)
            # actual finite leading labels and limiting coefficient monotonicity
            H=eprod([F(1+case),F(2+case)]*(r//2)+([F(3+case)] if r%2 else [])+a)
            for j in range(len(g)):
                check('finite_leading_label_limit',F(comb(m+j,m))*H[m+j]/H[m]<=g[j])
# Strict Rolle/Sturm isolation on distinct positive root banks.
for case in range(10):
    s=3+case%4;a=[F((j+1)**2+case,17+j) for j in range(s)]
    f=eprod(a);prev=None
    for j in range(s-1):
        p=der(f,j);B=brackets(p)
        check('trace_from_certified_roots',sum(l for l,u in B)<=p[1]/p[0]<=sum(u for l,u in B))
        if prev:
            for i,(l,u) in enumerate(B):
                check('certified_reciprocal_interlacing',prev[i][0]>u and l>prev[i+1][1])
        prev=B
# Fractional scalar inequality with b,t perfect h-th powers, z=1/h.
for h in range(2,30):
    for b0 in (F(0),F(1,8),F(2,3),F(1),F(2),F(7)):
        for t0 in (F(1,8),F(1),F(3),F(9)):
            b=b0**h;t=t0**h
            check('fractional_loss_scalar',b/(1+t*b)<=b0*t0**(1-h))
# Exact block threshold specialized to z=1/h and rational q, no floating limits.
for h in range(1,25):
    for q in (F(1),F(6,5),F(5,3),F(2),F(3),F(7)):
        X=2*q**(h+1);N=(X.numerator+X.denominator-1)//X.denominator
        check('block_ceiling',N>=X>N-1)
        # 2^(1/h)-1 >= 1/(2h), via (1+1/(2h))^h <=2.
        check('uniform_fractional_margin',(1+F(1,2*h))**h<=2)
        b=q*(1+F(1,2*h))
        check('block_root_ratio',(N/q)>=b**h)
        check('block_uniform_excess',(b-q)/(N-1)>F(1,4*h)*q**(-h))
print(json.dumps(dict(sorted(C.items())),sort_keys=True,indent=2))
