"""Independent tensor-entry verification of single-common packet regrouping."""
from pathlib import Path
import itertools as it,json
import sympy as sp

def vec(n):return sp.Matrix(sp.symbols(n+'0:3'))
X,Y,Z=[vec(w)for w in ('X','Y','Z')]
LA,LB,LC=[vec(w)for w in ('LA','LB','LC')]
Xt,Yt,Zu,Yu,Xp,Zq=[vec(w)for w in ('Xt','Yt','Zu','Yu','Xp','Zq')]
a,b,x,z,p,q,r=sp.symbols('a b x z p q r')
Y=q*LB;Xu=p*LA-X;Zt=r*LC-Z;Xt=X+x*Xu;Zu=z*LC-x*Zt
orig=[(X,Y,Z),(Xt,Yt,Zt),(Xu,Yu,Zu),(Xp,a*LB-Yt,Zt),(Xu+b*LA,q*LB-Yu,Zq)]
out=[(Xt-Xp,Yt-a*LB,Zt),(X,q*LB,Z),(Xt,a*LB,Zt),(Xu+b*LA,q*LB,Zq),(Xu,Yu,Zu),(Xu+b*LA,-Yu,Zq)]
for ix in it.product(range(3),repeat=3):
    f=lambda L:sum(sp.prod(w[i]for w,i in zip(s,ix))for s in L)
    assert sp.expand(f(orig)-f(out))==0
assert all(sp.Matrix.hstack(X,LA,W).det().expand()==0 for W in (Xt,Xu,Xu+b*LA))
assert all(sp.Matrix.hstack(Z,LC,W).det().expand()==0 for W in (Zt,Zu))
with Path('FMM-A1641-single-common-five-slot-regroup.json').open('x')as file:json.dump(dict(generic_coefficients=27,paired_rank_two_by_basis=True),file,indent=2)
