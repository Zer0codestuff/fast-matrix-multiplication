#!/usr/bin/env python3
"""Independent exact Strassen rank incidence + all Brent coefficients over Q(sqrt(3))."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json

class K:
    def __init__(self,a=0,b=0): self.a,self.b=F(a),F(b)
    def __add__(self,v):
        if not isinstance(v,K): v=K(v)
        return K(self.a+v.a,self.b+v.b)
    __radd__=__add__
    def __neg__(self):return K(-self.a,-self.b)
    def __sub__(self,v):return self+-asK(v)
    def __mul__(self,v):
        v=asK(v);return K(self.a*v.a+3*self.b*v.b,self.a*v.b+self.b*v.a)
    __rmul__=__mul__
    def __truediv__(self,v):
        v=asK(v);q=v.a*v.a-3*v.b*v.b
        assert q
        return self*K(v.a/q,-v.b/q)
    def __eq__(self,v):return (self.a,self.b)==(asK(v).a,asK(v).b)
    def __str__(self): return f'{self.a}+({self.b})sqrt(3)'
def asK(v): return v if isinstance(v,K) else K(v)
def T(x):return list(zip(*x))
def mm(x,y):return [[sum(s*t for s,t in zip(a,b)) for b in T(y)] for a in x]
def Det(x):return x[0][0]*x[1][1]-x[0][1]*x[1][0]
def Inv(x):
    d=Det(x);return [[x[1][1]/d,-x[0][1]/d],[-x[1][0]/d,x[0][0]/d]]
def make(v):return [list(map(asK,v[:2])),list(map(asK,v[2:]))]
def entries(x):return [y for row in x for y in row]
def sqF(x):return sum(y*y for y in entries(x))

raw_u=[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]
raw_v=[[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
raw_w=[[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]]
bank=[(make(u),make(v),T(make(w))) for u,v,w in zip(raw_u,raw_v,raw_w)]
P=[[K(1),K(F(1,2))],[K(0),K(0,F(1,2))]]
G=[[K(1),K(F(1,2))],[K(F(1,2)),K(1)]]
assert mm(T(P),P)==G
pinv=Inv(P)
def transform(bank,gs):
    return [tuple(mm(mm(gs[j],tt[j]),Inv(gs[(j+1)%3])) for j in range(3)) for tt in bank]
def brent(bank):
    for ij,jk,ki in product(range(4),repeat=3):
        q=sum(entries(a)[ij]*entries(b)[jk]*entries(c)[ki] for a,b,c in bank)
        assert q==int(ij%2==jk//2 and jk%2==ki//2 and ki%2==ij//2)
def rank1_int(M):
    n=[[x.a for x in row] for row in M]
    assert all(x.b==0 and x.a.denominator==1 for x in entries(M))
    assert Det(n)==0
    assert min(y for y in entries(n))>=-1 and max(y for y in entries(n))<=1
    u=next(c for c in T(n) if any(c)); i=next(i for i in range(2) if u[i])
    v=tuple(n[i][j]/u[i] for j in range(2))
    assert n==[[x*y for y in v] for x in u]
    return u,v
def canonical(v):
    z=next(x for x in v if x);return tuple(int(x/z) for x in v)
def J(v):return (-v[1],v[0])
lines=Counter({(1,0):2,(0,1):2,(1,-1):2})
lineproof=[]
for j in range(3):
    left=Counter(canonical(rank1_int(tt[j])[0]) for tt in bank[1:])
    right=Counter(canonical(J(rank1_int(tt[(j-1)%3])[1])) for tt in bank[1:])
    assert left==right==lines
    lineproof.append({str(x):n for x,n in left.items()})
brent(bank)
assert [sqF(a)*sqF(b)*sqF(c) for a,b,c in bank[1:]]==[4]*6
equi=transform(bank,(P,P,P))
brent(equi)
assert list(equi[0])==[make([1,0,0,1])]*3
assert all(Det(a)==0 and sqF(a)==F(4,3) for tt in equi[1:] for a in tt)
# Break the equality with a single unequal axis without conflating the top term:
broken=transform(bank,(P,P,make([1,0,0,1])))
brent(broken)
assert any(sqF(a)!=F(4,3) for tt in broken[1:] for a in tt)
# Exact dyadic concatenation of unipotents: approximate the 4 true elementary coefficients.
# diag(s,s^-1) = U(s-1)L(1)U(s^-1-1)L(-s).
# P/det(P)^(1/2) is that diagonal followed by U(1/2).
def U(t):return [[K(1),K(t)],[K(0),K(1)]]
def L(t):return [[K(1),K(0)],[K(t),K(1)]]
# Use rational Newton's method solely to choose dyadics, with no numerical assumptions in replay.
def sqrt(x):
    t=F(1)
    for _ in range(9):t=(t+x/t)/2
    return t
s=sqrt(2/sqrt(F(3)))
dya=[]
for q in [3,6,12,24]:
    clos=lambda x:F(round(x*2**q),2**q)
    dp=mm(mm(mm(mm(U(clos(s-1)),L(1)),U(clos(1/s-1))),L(-clos(s))),U(F(1,2)))
    assert Det(dp)==1
    bb=transform(bank,(dp,dp,dp));brent(bb)
    depth=max(x.a.denominator.bit_length()-1 for tt in bb for a in tt for x in entries(a))
    assert all(x.b==0 and (x.a.denominator & (x.a.denominator-1))==0 for tt in bb for a in tt for x in entries(a))
    dya.append(dict(primitive_rounding_bits=q,largest_displayed_coefficient_denominator_power=depth, tensor_equations=64))
report={'incidence_per_axis_for_primal_and_rotated_dual':lineproof,
        'exact_equality_six_rank_one_atom_squared_modes':'4/3, hence each atom product norm squared 64/27',
        'exact_strassen_six_rank_one_atom_squared_prod_norms':[4]*6,
        'full_Brent_checks':64*(3+len(dya)), 'dyadic_sequence_replay':dya,
        'note':'Algebraic exact replay certifies witness and incidence; global optimality invokes de Groote and analytic geometry in note.'}
Path('audit-D786-sharp-schatten.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
