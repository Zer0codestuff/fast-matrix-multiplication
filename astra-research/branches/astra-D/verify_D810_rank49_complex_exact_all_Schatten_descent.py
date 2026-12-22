#!/usr/bin/env python3
"""Exact Gaussian-rational 4x4/49 complex counterexample to product optimality."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import hashlib, gzip, json
from scout_D808_all_power_Hessian_tensorization import B, flat
import sympy as sp

n=4
I=sp.eye(n)
S0=sp.Matrix([[1,Q(1,2)],[Q(1,2),1]])
S=sp.kronecker_product(S0,S0)
SI=S.inv()
B0=[tuple(sp.Matrix(x) for x in t) for t in B]
X=sp.Matrix([[0,1],[1,0]])
E=(sp.eye(2)-X)/2
P=sp.kronecker_product(sp.eye(2),E)
Qp=sp.kronecker_product(E,sp.eye(2))
alpha=sp.Rational(3,5)+sp.I*sp.Rational(4,5)-1
G=I+alpha*P; H=I+sp.conjugate(alpha)*Qp
Gi=I+sp.conjugate(alpha)*P; Hi=I+alpha*Qp
def simp(A):return A.applyfunc(sp.expand)
def star(m):return SI*m.conjugate().T*S
assert simp(G*Gi)==I and simp(H*Hi)==I
assert star(G)==Gi and star(H)==Hi
rho=1+sp.re(alpha**2)/8
assert rho==sp.Rational(47,50)
def nrm(M):return simp(star(M)*M).trace()
def phi(t):return nrm(t[0])*nrm(t[1])*nrm(t[2])
picked={1,4}
T=[]
n0=n1=0
count=[0,0,0,0]
grams=0
for i,j in product(range(7),repeat=2):
    A,B1,C=(sp.kronecker_product(u,v) for u,v in zip(B0[i],B0[j]))
    ident=int(i in picked)+2*int(j in picked)
    count[ident]+=1
    v=phi((A,B1,C))
    n0+=v
    if ident==1:
        f=tuple(map(simp,(A*Gi,G*B1,C)))
    elif ident==2:
        f=tuple(map(simp,(A*Hi,H*B1,C)))
    elif ident==3:
        assert A*P==sp.zeros(n) and A*Qp==sp.zeros(n)
        f=tuple(map(simp,(A,(G+H-I)*B1,C)))
        assert simp(star(f[1])*f[1])==rho*simp(star(B1)*B1)
        grams+=1
        v*=rho
    else:f=(A,B1,C)
    assert all(any(A) for A in f)
    w=phi(f)
    assert w==v
    n1+=w
    T.append(f)
assert count==[25,10,10,4]
assert n0==sp.Rational(40000,81)
assert n1==n0-4*sp.Rational(64,27)**2*sp.Rational(3,50)
tot=0
for a,b,c in product(range(n*n),repeat=3):
    val=sp.expand(sum(x[a]*y[b]*z[c] for x,y,z in T))
    assert val==int(a%n==b//n and b%n==c//n and c%n==a//n)
    tot+=1
assert tot==4096

# Physical rational Gaussian representative, as a second exact comparator.
GG=sp.Matrix([[1,sp.Rational(1,2)],[0,sp.Rational(13,15)]])
GG=sp.kronecker_product(GG,GG)
GIG=GG.inv()
TG=[tuple(simp(GG*m*GIG) for m in r) for r in T]
nf=lambda m:sp.expand(sum(u*sp.conjugate(u) for u in m))
pG=sum(nf(a)*nf(b)*nf(c) for a,b,c in TG)
assert pG<n0
def tape(TT,name):
    f=f'4x4x4_m49_Qi_D810-{name}.json.gz'
    raw=(json.dumps([[[str(sp.re(v)),str(sp.im(v))] for v in m] for row in TT for m in row],separators=(',',':'))+'\n').encode()
    with open(f,'wb') as h:
        with gzip.GzipFile(filename='',fileobj=h,mode='wb',mtime=0) as g:g.write(raw)
    return dict(file=f,sha256_raw=hashlib.sha256(raw).hexdigest())
o=dict(terms=49,cohorts=count,exact_complex_Brent_checks=tot,weighted_B_Gram_identities=grams,
       Phi_base=str(n0),Phi_balanced_witness=str(n1),relative_drop=str((n0-n1)/n0),
       Phi_plain_Gaussian_rational=str(pG),Phi_plain_Gaussian_rational_approx=float(pG),
       rational_pullback=tape(T,'equilateral-pullback'),physical_rational=tape(TG,'plain-Schatten'))
Path('verify-D810-rank49-complex-exact-all-Schatten-descent.json').write_text(json.dumps(o,indent=2)+'\n')
print(json.dumps(o))
