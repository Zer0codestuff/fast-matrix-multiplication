"""Exact scalar and finite-size budgets. Read PROOF.md for the implications."""
from fractions import Fraction as F
from pathlib import Path
def need(v):
    if not v: raise ArithmeticError
def bounds(q):
    b=sum(F((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(48))
    return b,b+F(1,97*q**97)
p,h=[4*(x+y) for x,y in zip(bounds(2),bounds(3))]
data=[list(map(int,row.split())) for row in Path('points.txt').read_text().splitlines()]
need(data.pop(0)==[2048,958000] and len(data)==2048)
B=F(sum(r[4]+r[5] for r in data),2048*10**10)
need(3<p<h<F(22,7) and 2*h<B<3*p)
a=F('0.482659758755');l=F('0.109894297538')
X=3*a;Y=X-F('.958')
need(0<l<a and a+l<F('.6') and a-l<F('.375') and max(Y,a)+X<2 and X<F('1.45'))
need(2*(1+F(1,5))*2*12*7000+2*7000+100<10**6)
m=10**32;L=10**50;N=10**190
j=10**16
need(j*j==m and 20*m<N and 8*m<L)
e=F(60,j);f=10**5*m**3*F(10**7*(L+10*m),N)
w=F(L,L-4*m)
g0=(3*e+f)*w
g1=(24*(e+F(30,j))+F(16,m)+f)*w
g2=(3+F(12,m)+f)*w-3
need(g0<F(1,2))
cost=6*g0+g2*(1+2*g0)+8*(g1+6*g0)
need(0<cost<F(1,10**10))
goal=F('1.0374128')
gap=4*a*a+(p/B)**2-goal**2*(1+cost/2)**2
need(gap>0)
need(4*a*a+(h/B)**2<F('1.037413')**2)
print('PASS size inequality. N=10^190. Norm excess ceiling in units 10^-16:',-((-cost*10**16)//1))
print('PASS squared surplus floor in units 10^-16:',gap*10**16//1)
print('1.0374128 cleared, 1.037413 exceeds the limiting expression.')
