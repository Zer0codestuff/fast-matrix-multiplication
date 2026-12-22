"""Exact rational interval certificate for the seven-box + mirror and repeated P0/P1 menu."""
from fractions import Fraction as Q
from functools import lru_cache
import json
a=Q(628823,10**6)
upper=Q(12956,1000)
lower=Q(12955,1000)
# log(s)=2*atanh((s-1)/(s+1)). Explicit positive series plus geometric tail.
def log_bounds(s,N=32):
    v=Q(s-1,s+1)
    lo=2*sum(v**(2*k+1)/(2*k+1) for k in range(N))
    hi=lo+2*v**(2*N+1)/((2*N+1)*(1-v*v))
    return lo,hi
log2,log3=map(log_bounds,(2,3))
@lru_cache(None)
def power(s,u):
    a0,a1=log2 if s==2 else log3
    xlo,xhi=a*a0*u,a*a1*u
    assert 0<=xlo<=xhi<1
    def taylor(x,n):
        v=b=Q(1)
        for k in range(1,n+1):
            b=-b*x/k
            v+=b
        return v
    return (taylor(xhi,13),taylor(xlo,12))
@lru_cache(None)
def moments(u,v):
    a0,a1=power(2,u); b0,b1=power(2,v)
    c0,c1=power(2,1-u-v)
    e0,e1=power(3,u); f0,f1=power(3,1-u-v)
    def row(x,y,z,e,f):
        return 4*(x+z)**2,4*(1+y)**2,1+4*y+4*y*y+4*z+3*e,1+4*y+4*y*y+4*x+3*f
    return row(a0,b0,c0,e0,f0),row(a1,b1,c1,e1,f1)
def mid(a,b):return tuple((a0+b0)/2 for a0,b0 in zip(a,b))
Q0,Q1=Q(0),Q(1)
stack=[(((Q0,Q0),(Q1,Q0),(Q0,Q1)),0)]
nodes=0
depth=0
positives=0
while stack:
    T,k=stack.pop()
    nodes+=1
    depth=max(depth,k)
    vals=[moments(*p)[1] for p in T]
    if min(max(v) for v in zip(*vals))<=upper:
        positives+=1
        continue
    assert k<20,(T,k,vals)
    A,B,C=T
    D,E,F=mid(A,B),mid(B,C),mid(C,A)
    stack += [((A,D,F),k+1),((D,B,E),k+1),((F,E,C),k+1),((D,E,F),k+1)]
Lcheck=moments(Q(0),Q(4872,10000))[0]
assert min(Lcheck)>=lower
print(json.dumps(dict(gamma_exponent=str(a),unnormalized_two_bit_rate=[str(lower),str(upper)],subdivision_nodes=nodes,
    certified_triangles=positives,max_depth=depth,lower_witness=['0','609/1250'],
    lower_point_decimal=[float(u) for u in Lcheck],argument='Each of four moments is convex in 2D simplex; upper at each triangle via a common moment and exact upper bounds at vertices.'),indent=2))
