#!/usr/bin/env python3
"""Exact sparse Hessian slice, independently at 8x8; exact test of every dual second-jet obstruction."""
from scout_D808_all_power_Hessian_tensorization import *
from itertools import product
from functools import reduce
from fractions import Fraction as Q
import json

ue=(1,7,9)
ve=(7,1,9)
K3=lambda a,b,c: tuple(x*y*z for x,y,z in product(a,b,c))
AD=tuple(range(3))
SB=flat(S)
SIB=flat(SI)
def fN(A,B):return sum(u*v for u,v in zip(A,B))
def kp(u,v):return tuple(x*y for x,y in product(u,v))
def fM(A,B,n):return tuple(sum(A[i*n+k]*B[k*n+j] for k in range(n)) for i,j in product(range(n),repeat=2))
def digit_to_mode(R):
    F=list(R); assert len(F)==64
    return tuple(F[(a%2*2+b%2)*16+(a//2%2*2+b//2%2)*4+(a//4*2+b//4)] for a,b in product(range(8),repeat=2))
# Digit rows are high to low; above function has least important digit first;
# reverse K3 input explicitly.
def big(p,q,r):return digit_to_mode(K3(flat(r),flat(q),flat(p)))
FS=big(S,S,S)
FSI=big(SI,SI,SI)
FM=lambda A:fM(fM(FS,A,8),FSI,8)
def nb(tpl):return tuple(fN(FM(a),a) for a in tpl)
def xbig(I):return big(*(X[i] for i in I))
def atom_big(T):
    return [big(*(B[t][j] for t in T)) for j in AD]
def base_index(a,b,c):
    return tuple(sum(g*((a//8>>s&1)*2+(a%8>>s&1)) for g,a in zip((16,4,1),(a,b,c))) for s in (2,1,0))
def yctr(U,V,W):
    return sum(u*v*w*Y[a]*Y[b]*Y[c] for (i,u),(j,v),(k,w) in product(
        [(i,v) for i,v in enumerate(U) if v],[(i,v) for i,v in enumerate(V) if v],[(i,v) for i,v in enumerate(W) if v])
        for a,b,c in [base_index(i,j,k)])
def vector_hess(I,J):
    zz=Q(0);XI,XJ=xbig(I),xbig(J)
    def alpha(T,H):return tuple(-v for v in fM(T[0],H,8))
    def beta(T,H):return fM(H,T[1],8)
    for t in product(range(7),repeat=3):
        if any((i<7 and i!=tt) or (j<7 and j!=tt) for i,j,tt in zip(I,J,t)):continue
        T=atom_big(t)
        A,B0,C0=T
        u,w=alpha(T,XI),beta(T,XI)
        v,z=alpha(T,XJ),beta(T,XJ)
        dA,dB,dC=nb(T)
        zz+=dC*(dB*fN(FM(u),v)+dA*fN(FM(w),z)
                 +2*fN(FM(u),A)*fN(FM(z),B0)
                 +2*fN(FM(v),A)*fN(FM(w),B0))
        zz-=yctr(u,z,C0)+yctr(v,w,C0)
    return zz

h=[vector_hess(ue,ue),vector_hess(ue,ve),vector_hess(ve,ve)]
assert h==[exp_exact_at(0,0,i,j) for i,j in [(ue,ue),(ue,ve),(ve,ve)]]
assert h==[0,Q(204800,2187),0],h

# Rebuild the Boolean chart of the all-power tangent.  Take just degree-2
# mixed Brent terms of the two literal first-order directions; the pure
# terms already lift separately under conditional orthogonal gauges.
d={}
exec(Path('verify_D797_mixed_orthogonal_second_order_obstruction.py').read_text().split('H=sp.Matrix')[0],d)
Wi=d['Wi'];tags=d['tags']
def vec(b):return d['sp'].Matrix([b[0][i]*b[1][j]*b[2][k] for i,j,k in product(range(4),repeat=3)])
def bb(i,a,b):
    return vec([flat(mm(B[i][0],X[a])),flat(mm(X[b],B[i][1])),flat(B[i][2])])
data=[]
for i,j in ((ue,ve),(ve,ue)):
    fac=[]
    for a,b in zip(i,j):
        val=[tt for tt in range(7) if (a>=7 or a==tt) and (b>=7 or b==tt)]
        fac.append(Wi*sum((bb(tt,a,b) for tt in val),d['sp'].zeros(64,1)))
    data.append(fac)
coord=None
checked=0
for i,j,k in product(range(64),repeat=3):
    if tags[i]&tags[j]&tags[k]:continue
    checked+=1
    q=sum(r[i]*s[j]*t[k] for r,s,t in data)
    if q!=0:
        coord=([i,j,k],[tags[i],tags[j],tags[k]],str(q));break
assert coord is None
report=dict(direction1=list(ue),direction2=list(ve),basis='0..6 localized I; 7 symmetric swap; 8 S-symmetric traceless; 9 S-skew',
            direct_rational_hessian_slice=[str(q) for q in h], negative_coefficient_for_difference=str(h[0]-2*h[1]+h[2]),
            nonzero_Brent_quotient_coordinate=coord, Brent_quotient_checks=checked, second_order_compatible=True, exact_curve_descent=False)
Path('verify-D808-negative-second-order-compatible-tangent.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
