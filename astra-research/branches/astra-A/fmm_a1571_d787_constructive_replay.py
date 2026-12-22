"""Independently replay rational witnesses and the printed Eq.(36) of DPS."""
import itertools as it, sympy as sp, json
from fractions import Fraction as Q
from pathlib import Path

L0=[
 [(1,0,0,1),(1,0,0,1),(1,0,0,1)],
 [(0,0,1,1),(1,0,0,0),(0,0,1,-1)],
 [(1,0,0,0),(0,1,0,-1),(0,1,0,1)],
 [(0,0,0,1),(-1,0,1,0),(1,0,1,0)],
 [(1,1,0,0),(0,0,0,1),(-1,1,0,0)],
 [(-1,0,1,0),(1,1,0,0),(0,0,0,1)],
 [(0,1,0,-1),(0,0,1,1),(1,0,0,0)],
]
def bound(r,n=66):
    r=Q(str(r))
    a,b=Q(0),Q(1)+r
    for _ in range(n):
        c=(a+b)/2
        if c*c <= r: a=c
        else:b=c
    assert a*a<=r<b*b
    return a,b

def main():
 t=sp.sqrt(3);h=sp.Rational(1,2)
 L=[[t/2,h,h,t/6],[0,0,1,-t/3],[0,1,0,t/3],[0,0,0,-2/t],
    [-t/2,-h,h,-t/2],[-t/2,-h,h,t/6],[-t/2,h,h,-t/6]]
 R=[[0,2/t,0,0],[-1,t/3,0,0],[0,t/3,0,-1],
    [h,-t/6,t/2,-h],[-h,t/2,-t/2,-h],[h,t/6,t/2,h],[h,t/6,-t/2,-h]]
 O=[[t/6,h,h,t/2],[-t/3,0,-1,0],[t/3,-1,0,0],[t/6,-h,-h,t/2],
    [t/2,-h,h,t/2],[-t/6,-h,h,t/2],[-2/t,0,0,0]]
 def sr(x):return sp.simplify(sp.sqrt(x))
 def n2(q):return sum(u*u for u in q)
 def brent(S,cyclic,transposed_inputs=False):
    for (i,j,k) in it.product(range(4),repeat=3):
        q=sum(U[i]*V[j]*W[k] for U,V,W in S)
        a,b=divmod(i,2);c,e=divmod(j,2);f,g=divmod(k,2)
        if transposed_inputs:a,b,c,e=b,a,e,c
        assert sp.expand(q)==int((b==c and e==f and g==a) if cyclic else (b==c and e==g and f==a)),(i,j,k,q)
 w=[sr(n2(a)*n2(b)) for a,b in zip(L,R)]
 assert w==[sp.Rational(4,3)]*4+[2]+[sp.Rational(4,3)]*2
 b=[sp.simplify(sum(v*abs(out[j]) for v,out in zip(w,O))) for j in range(4)]
 assert b==[31*t/9,sp.Rational(13,3),sp.Rational(13,3),3*t]
 brent(list(zip(L,R,O)),False)
 result=[]
 for y0,y1,y2 in [(sp.Rational(33,38),sp.Rational(66,79),sp.Rational(43,57)),(sp.Rational(13,15),sp.Rational(14,17),sp.Rational(3,4))]:
    H=lambda y:sp.Matrix([[1,h],[0,y]])
    G=[H(y0),H(y1),sp.Matrix([[1,-1],[1,1]])*H(y2)]
    S=[]
    for a0,b0,c0 in L0:
      S.append([G[0]*sp.Matrix(2,2,a0)*G[1].inv(),
                G[1]*sp.Matrix(2,2,b0)*G[2].inv(),
                G[2]*sp.Matrix(2,2,c0).T*G[0].inv()])
    brent(S,True)
    bounds=[[bound(n2(a)*n2(b)*c[j]**2) for a,b,c in S]for j in range(4)]
    z=[(sum(a for a,b in col),sum(b for a,b in col)) for col in bounds]
    hi=max(b for a,b in z)
    assert hi<(Q(5107935,1000000) if y0==sp.Rational(33,38) else Q(51085,10000))
    b_lo,_=bound(Q(31,9)**2*3)
    result.append(dict(ys=list(map(str,[y0,y1,y2])),brent=64,coordinates=[[str(a),str(b)]for a,b in z],
                       decimal_approx=[float(a) for a,b in z],cert_improvement_lower=str(1-hi/b_lo)))
    if y0==sp.Rational(33,38):assert 1-hi/b_lo>Q(1437,10000)
 out=dict(Eq36_Brent=64,Eq36_weights=list(map(str,w)),Eq36_sums=list(map(str,b)),witnesses=result)
 with Path('FMM-A1571-independent-D787-constructive-replay-result.json').open('x')as file:json.dump(out,file,indent=2)
 print(out)
if __name__=='__main__':main()
