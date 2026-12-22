#!/usr/bin/env python3
"""Fano zero packets: independent coefficient, tangent, carry, minimal-column replay."""
from itertools import product
from pathlib import Path
from collections import Counter
import json
from prepare_and_replay import bits
def dot(x,y):return (x&y).bit_count()%2
def xor(L):
 z=0
 for u in L:z^=u
 return z
def span(B):
 L=[0]
 for x in B:L += [y^x for y in L]
 assert len(set(L))==len(L)
 return L
def rise(T,U,V):
 a,b,c=T
 return sum(1<<(V*(U*i+j)+k) for i in bits(a) for j in bits(b) for k in bits(c))
def tangent(T,D):
 for v in T:
  for i,t in enumerate(D):
   for j in range(t):
    x=list(v);x[i]=1<<j
    yield rise(x,*D[1:])
def base(X):
 B={}
 for v in X:
  while v:
   t=v.bit_length()-1
   if t not in B:B[t]=v;break
   v^=B[t]
 return B
def packet(U,W):
 d=len(U);cols=[sum(((a>>j)&1)<<i for i,a in enumerate(U)) for j in range(7)]
 D=[];diag_terms=[];H=span(W);alphas=[tuple(bits(w)) for w in H[1:]]
 for x in range(1,1<<d):
  z=xor(U[j] for j in bits(x))
  for w,J in zip(H[1:],alphas):
   if z&w:continue
   D.append((x,w,w));diag_terms.append((x,w))
   for j in J:D.append((x,1<<j,w^(1<<j)))
 return D,diag_terms,cols
def cert(D,cols):
 shape=(max(cols).bit_length(),7,7)
 phi=xor(rise((a,1<<j,1<<j),7,7) for j,a in enumerate(cols))
 sums=[0]*(shape[0]*49)
 for u in D:
  for i in bits(rise(u,7,7)):sums[i]+=1
 assert all(x%2==0 for x in sums)
 assert not any(dot(phi,v) for v in tangent(D,shape))
 h=sum(sums[i]//2 for i in bits(phi))
 assert h%2
 J=base(tangent(D,shape))
 assert len(J)==len(sums)-1
 legal=Counter()
 eva={x:sum(dot(x,v)<<j for j,v in enumerate(cols)) for x in range(1,1<<shape[0])}
 ker={u for u in range(128) if xor(cols[j] for j in bits(u))==0}
 for a,b,c in product(range(1,1<<shape[0]),range(1,128),range(1,128)):
  if b&c not in ker or eva[a]&(b|c):continue
  legal[(bool(b&c),b.bit_count(),c.bit_count())]+=1
 return {'shape':shape,'products':len(D),'binary_coefficients_checked':len(sums),'jacobian_rank':len(J),
         'carry_integer_pairing':h,'legal_types':[[*k,u] for k,u in sorted(legal.items())],'dual_cp_length':7}
# Row code of all nonzero binary columns a=1,...,7.
L=[sum(1<<(a-1) for a in range(1,8) if a>>k&1) for k in range(3)]
W=base(x for x in range(1,128) if all(not dot(x,v) for v in L))
W=list(W.values())
D,H,A=packet(L,W);D1,H1,A1=packet(W,L)
assert len(D)==28 and len(D1)==35 and len(H)==len(H1)==7
j=cert(D,A);j1=cert(D1,A1)
assert j['carry_integer_pairing']==9
assert sum(u for x,y,z,u in j['legal_types'])==91
# Embed the packet in three coordinate spaces of ordinary square MM6.
n=6
axes=[[n*i+j for i in (0,1) for j in (0,1)][:3],
      [n*j+k for j in range(2,5) for k in range(3)][:7],
      [n*k+i for k in range(3,6) for i in range(2,5)][:7]]
def embed(u,A):return sum(1<<A[i] for i in bits(u))
def E(t):return tuple(embed(u,a) for u,a in zip(t,axes))
native=[(1<<(n*i+j),1<<(n*j+k),1<<(n*k+i)) for i,j,k in product(range(n),repeat=3)]
F=list(map(E,D));G=native+F
R=xor(rise(s,n*n,n*n) for s in native)
assert xor(rise(s,n*n,n*n) for s in G)==R
Phi=xor(rise(E((a,1<<j,1<<j)),n*n,n*n) for j,a in enumerate(A))
assert not any(dot(Phi,v) for v in tangent(G,(n*n,)*3))
assert Phi&R==0 # even the literal integer supports are disjoint here.
P=Path(__file__).resolve().parent
result={'Fano':j,'dual_Fano':j1,'Fano_profile':A,'dual_Fano_profile':A1,'Fano_terms':D,'dual_Fano_terms':D1,
        'MM6':{'axes':axes,'native_products':len(native),'products':len(G),'binary_coefficients_checked':(n*n)**3}}
(P/'fano_zero_packet_certificate_result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ('Fano','dual_Fano','MM6')},separators=(',',':')))
