#!/usr/bin/env python3
"""Exact Q(zeta)(y) 12-product crossing arc, complete coefficient replay and separated seed."""
from fractions import Fraction as Gq
from itertools import product
from math import gcd,isqrt,lcm
from hashlib import sha256
from pathlib import Path
import json
import numpy as np
from flint import fmpz_poly
pre=Path('scout_D1133_DPS48_split_tenth_packet_tangent.py').read_text()
exec(pre[:pre.index('D=json.loads')])
Aold=A
W=[33,34,35,37,38,39,40,41,43,44,46,47]
def cv(t):return tuple(Gq(z)for z in t)
def inv(x):
 a,b=x;n=a*a+a*b+b*b
 assert n
 return (Gq(a+b)/n,-Gq(b)/n)
def rr(x,p):
    N=isqrt((p-1)//2)
    a,y=p,x;b,z=0,1
    while abs(y)>N:
      t=a//y;a,y=y,a-t*y;b,z=z,b-t*z
    if not z or abs(z)>N or gcd(y,z)!=1:return None
    h=Gq(y,z)
    return h if (h.numerator-x*h.denominator)%p==0 else None
def crt(data):
 v,M=0,1
 for x,p in data:v+=M*((x-v)*pow(M,-1,p)%p);M*=p
 return rr(v,M)
P=(65521,262147)
A=[[json.loads(Path(f'scout-D1157-DPS48-twelve-native-sector-{p}-{i}-reparam.json').read_text())for i in range(2)]for p in P]
assert len({tuple(x['free_old'])for q0 in A for x in q0})==1
def RC(xs):
 c0=[];c1=[]
 for pp,dd,A0 in zip(P,xs,A):
  z0,z1=[v['z']for v in A0]
  b=(dd[1]-dd[0])*pow(z1-z0,-1,pp)%pp
  c0.append(((dd[0]-b*z0)%pp,pp));c1.append((b,pp))
 out=(crt(c0),crt(c1))
 assert None not in out
 return out
S00=[]
for h,a in product(range(12),range(3)):
    i=3*h+a
    T=[[x['factors'][i]for x in q0]for q0 in A]
    n,d=next((len(t[1]),len(t[0]))for r0 in T for t in r0)
    assert all(len(t[0])==d and len(t[1])==n for r0 in T for t in r0)
    D=[RC([[t[0][j]for t in r0]for r0 in T])for j in range(d)]
    U=[[RC([[t[1][k][j]for t in r0]for r0 in T])for k in range(n)]for j in range(16)]
    assert D[0]==(1,0)
    S00.append((D,U))
print('all interpolated degrees',[(len(U[0])-1,len(D)-1)for D,U in S00],flush=True)

# From the original integral seed, check the eight native sector weights exactly.
source=Path('verify-D1046-DPS48-all-ring-336-Eisenstein.json')
D=json.loads(source.read_text());assert D['denominator']==1
U=np.array(D['term_factors'],np.int64).reshape(48,7,3,4,2,4,2).transpose(0,1,2,3,5,4,6).reshape(48,7,3,16,2,2)
Lambda=[]
for k,h in enumerate(W):
 C0={}
 for t,a in product(range(7),range(3)):
    l,r=(list(map(list,zip(*S))),list(map(list,zip(*Aold)))) if a<2 else (Aold,S)
    T=[mm(mm(l,[[(int(z),0)for z in row]for row in M]),r)for M in U[h,t,a]]
    for s in range(4):
        ray=V[a][h][s];j=next(j for j,v in enumerate(ray)if any(v))
        P0=[M[s//2][s%2]for M in T]
        c=mul(P0[j],inv(ray[j]))
        assert all(mul(c,x)==y for x,y in zip(ray,P0))
        C0[t,a,s]=c
 W0={}
 for za,zb,zc in product(range(4),repeat=3):
    K0=(0,0)
    for t in range(7):K0=add(K0,mul(mul(C0[t,0,za],C0[t,1,zb]),C0[t,2,zc]))
    i,j=divmod(za,2);j2,k2=divmod(zb,2);i2,k3=divmod(zc,2)
    if i==i2 and j==j2 and k2==k3:
        assert any(K0);W0[i,j,k2]=K0
    else:assert not any(K0)
 # Explicit diagonal equivalence to ordinary MM2 on these eight coefficients.
 Y={(j,k2):W0[0,j,k2]for j,k2 in product(range(2),repeat=2)}
 C={(0,k2):(1,0)for k2 in range(2)}
 C.update({(1,k2):mul(W0[1,0,k2],inv(Y[0,k2]))for k2 in range(2)})
 X={(0,0):(1,0),(0,1):(1,0),(1,0):(1,0),(1,1):mul(mul(W0[1,1,0],inv(Y[1,0])),inv(C[1,0]))}
 assert all(mul(mul(X[i,j],Y[j,k2]),C[i,k2])==v for (i,j,k2),v in W0.items())
 for a in range(3):
    ref=[cv(x)for x in V[a][h][0]]
    if a==2:ref=[mul(x,W0[0,0,0])for x in ref]
    U0=[U[0]for U in S00[3*k+a][1]]
    assert U0==ref,(h,a)
 Lambda.append(dict(leaf=h,weights=[(k2,[str(z)for z in v])for k2,v in sorted(W0.items())]))
 print('native matched pure',h,W0[0,0,0],flush=True)

def poly(K,s):
  return tuple(fmpz_poly([int(t[i]*s)for t in K])for i in range(2))
one=(fmpz_poly([1]),fmpz_poly())
Z=[lcm(*(z.denominator for v in D+sum(U,[])for z in v))for D,U in S00]
D=[poly(S00[i][0],Z[i])for i in range(36)]
U=[[poly(v,Z[i])for v in S00[i][1]]for i in range(36)]
def times(x):
   f=one
   for z in x:f=mul(f,z)
   return f
E=times(D);e=E[0][0];assert e and not E[1][0]
DD=[times(d for i,d in enumerate(D)if i//3!=j)for j in range(12)]
assert all(mul(DD[j],times(D[3*j:3*j+3]))==E for j in range(12))
checks=0
for coord in product(range(16),repeat=3):
 H0=(fmpz_poly(),fmpz_poly())
 for h in range(12):
    H0=add(H0,mul(DD[h],times(U[3*h+a][coord[a]]for a in range(3))))
 assert (H0[0]*e,H0[1]*e)==mul(E,(H0[0][0],H0[1][0])),coord
 checks+=1
# Exact derivative witness exits the native line.
M=[]
for h,a in product(range(12),range(3)):
 i=3*h+a; C0=U[i];p0=next(p for p,r in enumerate(C0)if r[0][0] or r[1][0])
 for j,r in enumerate(C0):
    v=add(mul((C0[p0][0][0],C0[p0][1][0]),(r[0][1],r[1][1])),
          neg(mul((r[0][0],r[1][0]),(C0[p0][0][1],C0[p0][1][1]))))
    if any(v):M.append([W[h],a,p0,j,*map(str,v)]);break
assert set(m[0]for m in M)==set(W)
print('coefficient polynomials',checks,'denominator degree',max(e.degree()for e in E),'moving factor lines',len(M),flush=True)
f=lambda v:[str(v[0]),str(v[1])]
Q0=dict(field='z²-z+1',parameter='y',W=W,Lambda=Lambda,checked_full_polynomials=checks,
        max_total_denominator_degree=max(e.degree()for e in E),moving_line_derivative_witness=M,
        native_source_sha=sha256(source.read_bytes()).hexdigest(),
        factors=[dict(den=[f(x)for x in d],num=[[f(x)for x in t]for t in u])for d,u in S00])
sz=json.dumps(Q0,separators=(',',':'))+'\n';p=Path('verify-D1158-DPS48-twelve-product-exact-first-mixed-arc.json');p.write_text(sz)
print(p,sha256(sz.encode()).hexdigest())
