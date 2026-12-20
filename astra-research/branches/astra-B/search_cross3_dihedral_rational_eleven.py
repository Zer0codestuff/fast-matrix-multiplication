"""Finite exact rational orbit-gluing search on the known 6+3+2 chart."""
from pathlib import Path
from fractions import Fraction as F
from math import gcd,isqrt,sqrt,lcm
from itertools import product
import json,time,sys

def coeff(p):
    u=F((p+2)**2,4*(p+3));v=F((p+2)**2*(p+6),12*(p+3)**2);z=F(6*p,(p+3)**2)
    a0,a1=F(2*(p+8),9),-6*v**3
    b0,b1=F(2*(p+2)),-6*v*u*u
    c0,c1=F(2*(p-1)),-2*u**3
    P=[F(0)]*4
    for i,j,k in product(range(2),repeat=3):
        P[i+j+k]+=(9*(a0,a1)[i]*(c0,c1)[j]*(c0,c1)[k]-(b0,b1)[i]*(b0,b1)[j]*(b0,b1)[k])/(3*z)
    assert not P[-1]
    d=lcm(*(x.denominator for x in P));D=tuple(int(x*d)for x in P[:-1])
    return D,d,c0,c1
def check(p,H):
    (c,b,a),d,C0,C1=coeff(p);assert a<0
    delta=b*b-4*a*c
    if delta<=0:return dict(p=p,count=0,reason='negative quadratic')
    v=sorted([(-b+sqrt(delta))/(2*a),(-b-sqrt(delta))/(2*a)])
    L,R=sqrt(max(v[0],0)),sqrt(max(v[1],0));ss=0
    D=[[int(i in {q*q%j for q in range(j)})for i in range(j)]for j in (64,63,65,11,17,19,23,29)]
    for q in range(1,H+1):
        q2=q*q;lo=int(q*L)-1;hi=int(q*R)+2
        for n in range(max(lo,1),hi+1):
            if gcd(q,n)>1:continue
            n2=n*n;t=d*(a*n2*n2+b*n2*q2+c*q2*q2)
            if t<=0:continue
            ss+=1
            if not all(W[t%len(W)]for W in D):continue
            s=isqrt(t)
            if s*s==t:
                y=F(n,q)
                if C0+C1*y*y==0:continue
                return dict(p=p,count=ss,found=str(y),sphere=str(F(s,d*q2)),coefficients=(a,b,c,d))
    return dict(p=p,count=ss,max_denominator=H,t_interval=[L,R])
def run(P,H):
    R=[];tt=time.monotonic()
    for p in range(1,P+1):
        if p in (1,2,3):R.append(check(p,H*3))
        else:R.append(check(p,H))
        print(R[-1],time.monotonic()-tt,flush=True)
    Path(f'B-E35-CROSS3-DIHEDRAL-ELEVEN-SEARCH-p{P}-d{H}.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
