from fractions import Fraction as F
from math import comb
import json

class C:
    __slots__=('a','b')
    def __init__(self,a=0,b=0):self.a=F(a);self.b=F(b)
    def __add__(self,z):
        z=asC(z);return C(self.a+z.a,self.b+z.b)
    __radd__=__add__
    def __neg__(self):return C(-self.a,-self.b)
    def __sub__(self,z):return self+-asC(z)
    def __rsub__(self,z):return asC(z)+-self
    def __mul__(self,z):
        z=asC(z);return C(self.a*z.a-self.b*z.b,self.a*z.b+self.b*z.a)
    __rmul__=__mul__
    def star(self):return C(self.a,-self.b)
    def n2(self):return self.a*self.a+self.b*self.b
    def __pow__(self,n):
        r=C(1);b=self
        while n:
            if n&1:r=r*b
            b=b*b;n//=2
        return r
    def __eq__(self,z):
        z=asC(z);return self.a==z.a and self.b==z.b
def asC(z):return z if isinstance(z,C) else C(z)
def add(a,b):return [x+y for x,y in zip(a,b)]
def scale(a,b):return [a*x for x in b]
def mv(A,x):return [sum(a*b for a,b in zip(row,x)) for row in A]
def dot(x,y):return sum(a.star()*b for a,b in zip(x,y))
def horner(q,w):
    r=C(0)
    for a in reversed(q):r=r*w+a
    return r
counts=dict(polynomial=0,center_predicate=0,recurrence=0,cell_margin=0)
for gamma in [F(0),F(1,8),F(-1,4)]:
    for l0,l1 in [(C(-1),C(F(1,2),F(1,4))),(C(F(3,8),F(1,8)),C(F(7,8),F(-1,4))),(C(F(1,3)),C(F(1,3)))]:
        A=[[l0,gamma*(l1-l0)],[C(0),l1]]
        g=[C(F(2,3),F(-1,7)),C(F(3,8),F(1,5))]
        ps=[g]
        for j in range(10):ps.append(mv(A,ps[-1]))
        # Actual literal Krylov recurrence from annihilating quadratic for this
        # triangular similar matrix, including repeated scalar labels.
        syn=ps[:2]
        for j in range(2,11):
            syn.append(add(scale(l0+l1,syn[-1]),scale(-l0*l1,syn[-2])))
            assert syn[-1]==ps[j];counts['recurrence']+=2
        G=[[dot(x,y) for y in ps] for x in ps]
        for q in [[C(1)]+[C(F((-1)**j,j+2),F(j,32)) for j in range(1,6)],
                  [C(0)]*5+[C(1)]]:
            d=len(q)-1
            # Expand complex polynomial in w and conj(w), then contract
            # all coefficients against the actual vector Gram.
            coeff=[[C(0)]*(d+1) for _ in range(d+1)]
            for k in range(d+1):
                for i in range(d-k+1):coeff[k][i]=q[i+k]*comb(i+k,k)*(-1)**i
            M=[[sum(coeff[k][i].star()*G[k][l]*coeff[l][j] for k in range(d+1) for l in range(d+1)) for j in range(d+1)] for i in range(d+1)]
            for w in [C(0),C(F(-1,4),F(-1,8)),C(F(1,2),F(3,8)),C(F(3,4))]:
                pred=sum(M[i][j]*w.star()**i*w**j for i in range(d+1) for j in range(d+1))
                p=[horner(row,w) for row in coeff]
                vec=[C(0),C(0)]
                for a,x in zip(p,ps):vec=add(vec,scale(a,x))
                assert pred==dot(vec,vec) and pred.b==0;counts['polynomial']+=1
                if q[-1]==1 and all(a==0 for a in q[:-1]):
                    for theta in [F(1,8),F(1,2),F(1),F(4)]:
                        assert (pred.a<=theta**(2*d)*dot(g,g).a)==(dot(vec,vec).a<=theta**(2*d)*dot(g,g).a)
                        counts['center_predicate']+=1
# Exact geometric output rounding guard for witness soundness and desired
# label coverage, using rational CC cell offsets, no fine-grid filtering.
for c1 in [F(1),F(3,2),F(7,4)]:
    t=c1/2
    for alpha in [F(1,16),F(1,32),F(1,64)]:
        for Delta_lo in [F(1,4),F(1),F(2)]:
            eps=F(1,16);e=(1-alpha)*eps*Delta_lo;h=alpha*eps*Delta_lo/4
            w=C(F(1,2),F(1,4));u=C(F(3,5),F(4,5));z=w+t*e*u
            for i in range(-2,3):
                for j in range(-2,3):
                    wc=w+C(F(i,4)*h,F(j,4)*h)
                    rep=wc+t*e*u
                    assert (rep-w).n2()<=(eps*Delta_lo)**2
                    for lam in [z+C(e),z+C(-e),z+C(0,e),z+C(F(3,5)*e,F(4,5)*e)]:
                        assert (rep-lam).n2()<=(eps*Delta_lo)**2
                        counts['cell_margin']+=1
print(json.dumps(counts,sort_keys=True))
