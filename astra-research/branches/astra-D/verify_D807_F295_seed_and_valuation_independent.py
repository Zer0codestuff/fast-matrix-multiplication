#!/usr/bin/env python3
"""Independent exact reconstruction from scalar Strassen's M1...M7."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt, lcm
import json

# ab entries (a00,a01,a10,a11); output coefficients (r00,r01,r10,r11).
p = (
    ((1,0,0,1),(1,0,0,1),(1,0,0,1)),
    ((0,0,1,1),(1,0,0,0),(0,0,1,-1)),
    ((1,0,0,0),(0,1,0,-1),(0,1,0,1)),
    ((0,0,0,1),(-1,0,1,0),(1,0,1,0)),
    ((1,1,0,0),(0,0,0,1),(-1,1,0,0)),
    ((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
    ((0,1,0,-1),(0,0,1,1),(1,0,0,0)),
)
def tr(a): return (a[0],a[2],a[1],a[3])
def mul(a,b): return tuple(sum(a[i*2+k]*b[k*2+j] for k in range(2)) for i,j in product(range(2),repeat=2))
def H(w): return (Q(1),Q(1,2),Q(0),w)
def I(w): return (Q(1),-Q(1,2)/w,Q(0),1/w)
y,z=Q(127,121),Q(61,68)
T=[(mul(mul(H(y),a),I(z)),mul(mul(H(z),b),I(y)),mul(mul(H(y),tr(c)),I(y))) for a,b,c in p]
def flip(a,i,j): return tuple(a[2*(r^i)+(s^j)] for r,s in product(range(2),repeat=2))
checks=0
for i,j in product(range(2),repeat=2):
    K=[(flip(a,i,0),flip(b,0,j),flip(c,j,i)) for a,b,c in T]
    for u,v,w in product(range(4),repeat=3):
        assert sum(a[u]*b[v]*c[w] for a,b,c in K)==(u%2==v//2 and v%2==w//2 and w%2==u//2)
        checks+=1
def v_z(n):
    n=abs(n); assert n
    return (n & -n).bit_length()-1
def v(a): return v_z(a.numerator)-v_z(a.denominator)
groups={}
for a,b,c in T:
    q=sum(x*x for x in a)*sum(x*x for x in b)
    c=tuple(map(abs,c)); L=sum(c)
    groups.setdefault((q,L),[]).append(c)
rows=[]
mins=[]
vals=[]
mlo=Q(0); mhi=Q(0); Bhi=Q(0)
D=10**14
J=4*lcm(*(q.denominator*x.denominator for (q,_),tt in groups.items() for c in tt for x in c))
for (q,L),tt in sorted(groups.items(),key=lambda i:len(i[1])):
    atom=min(v(x)+Q(v(q),2) for c in tt for x in c if x)
    term=v(L)+Q(v(q),2); full=term+v_z(len(tt))
    rows.append([len(tt),str(q),str(L),str(atom),str(term),str(full)])
    mins.append(atom); vals.append(full)
    h=isqrt((D*D*q.numerator)//q.denominator)
    assert Q(h,D)**2<=q<Q(h+1,D)**2
    mlo+=len(tt)*L*Q(h,4*D); mhi+=len(tt)*L*Q(h+1,4*D)
    Bhi=max(Bhi,max(map(max,tt))*Q(h+1,D))
assert checks==256 and sorted(vals)==[-3,-1,-1] and min(mins)==-4
assert min(vals)-2==-5 and (min(mins)+4,min(vals)-2+4)==(0,-1)
assert Bhi<mlo<mhi<Q('4.470367')
o={'Brent_equations':checks,'group_rows':rows,'minimum_atom_valuation':str(min(mins)),
'valuation_true_mean':str(min(vals)-2),'valuation_of_16m':'-1',
'exact_mean_interval':[str(mlo),str(mhi)],'max_coefficient_upper':str(Bhi),'J':J}
open('verify-D807-F295-seed-and-valuation-independent.json','w').write(json.dumps(o,indent=2)+'\n')
print(json.dumps(o))
