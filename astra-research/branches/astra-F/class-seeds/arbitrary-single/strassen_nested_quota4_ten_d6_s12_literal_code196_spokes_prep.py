#!/usr/bin/env python3
"""Force different exterior classes and exact literal pairs on the same heavy gauges."""
from collections import Counter,defaultdict
from itertools import combinations
from functools import lru_cache
import json
from strassen_nested_quota3_nine_code_utility import xor,bits
N='strassen_nested_quota4_ten_d6_s12'
J=json.load(open(N+'_joint_gauge_embeddings_corrected_m0.map.json'))
Fm=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')]
F=Fm[:7];G=[list(zip(row[::3],row[1::3],row[2::3])) for row in Fm[8:]]
LL=((0,1,5),(0,2,3),(0,4,6));Geom=[list(map(int,l.split())) for l in open('strassen_nested_quota3_corrected_geometry_d6_s12_distance_m0.txt')]
def dy(a,b):return xor(b<<(4*j) for j in bits(a))
Base={}
for i,(a,b,c) in enumerate(F):
 x=dy(a,b);u=1<<i
 while x:
  j=x.bit_length()-1
  if j not in Base:Base[j]=(x,u);break
  y,v=Base[j];x^=y;u^=v
assert len(Base)==7
def ordy(a,b):
 z=dy(a,b);u=0
 for j,(x,v) in sorted(Base.items(),reverse=True):
  if z>>j&1:z^=x;u^=v
 return z,u
Outer=[[ordy(a,b) for b in range(16)] for a in range(16)]
M=defaultdict(int)
for j,g in enumerate(G):
 S=[dy(a,b) for a,b,c in g]
 for u in range(128):M[xor(S[k] for k in bits(u))]|=1<<j
@lru_cache(None)
def dyad(p):
 a,b=p;i0=[0]*7;z=[]
 for i in range(4):
  for j in range(4):
   r,t=Outer[a>>(4*i)&15][b>>(4*j)&15];z.append(r)
   for s in bits(t):i0[s]|=1<<(4*i+j)
 return tuple(z),tuple(i0)
R=defaultdict(set);raw=Counter();claimed={}
for line in open(N+'_pair_options_corrected_m0.txt'):
 tag,*v=line.split();v=list(map(int,v))
 if tag=='profile':
  g,n=v[-2:];f=v[:7];assert Geom[g][:7]==f;assert g not in claimed;claimed[g]=n
  H=[dy(F[e][2],t) for e in range(7) for t in bits(f[e])]
  W=[0];Z={0}
  for x in H:
   if x not in Z:W+=[v^x for v in W];Z=set(W)
  assert len(W)==64
  coeff={v:i for i,v in enumerate(W)}
  P={sum(((p&coeff[x]).bit_count()%2)<<j for j,x in enumerate(H)):p for p in range(64)}
 else:
  assert tag=='pair' and len(v)==13 and v[5]==0 and v[4] in P and v[4]
  u,t=tuple(v[:2]),tuple(v[2:4]);assert u!=t
  raw[g]+=1;R[g].add((P[v[4]],min(u,t),max(u,t),tuple(v[6:])))
assert raw==Counter({g:n for g,n in claimed.items() if n})
A={}
for q,X in R.items():
 Y=sorted(X);Z=defaultdict(int);D=defaultdict(int)
 for j,(p,u,v,H) in enumerate(Y):
  D[p]|=1<<j
  for e,h in enumerate(H):
   for t in bits(h):Z[e,t]|=1<<j
 A[q]=(Y,Z,D)
@lru_cache(None)
def unpack(id0,g):
 modes=J[id0][2];F={0:(g&63)-1};assert F[0]>=0
 for i,m in enumerate(modes):
  h,k=LL[m][1:]
  F[h]=(g>>(6*(2*i+1))&63)-1
  F[k]=(g>>(6*(2*i+2))&63)-1
 assert all(0<=v<36 for v in F.values())
 return tuple(sorted(F.items()))
@lru_cache(None)
def paircheck(q,GG,p,t):
 if q not in A:return False
 L,Z,D=A[q]
 O=(1<<len(L))-1
 for e,g in GG:O&=Z[e,g]
 P=O&D[p]
 if not P:return False
 if not t:return True
 T=O&D[t]
 if not T:return False
 for j in bits(P):
  _,a,b,H=L[j];r,U=dyad(a)
  for k in bits(T):
   _,c,d,I=L[k]
   if len({a,b,c,d})!=4:continue
   J0=tuple(x&y for x,y in zip(H,I))
   if not all(J0):continue
   s,V=dyad(c)
   if r!=s:return True
   allow=list(J0)
   for e,g in GG:allow[e]&=1<<g
   assert all(allow)
   if any(v&~M[x^y] for v,x,y in zip(allow,U,V)):return True
 return False

JA={int(i):P for i,P in json.load(open(N+'_incidence_embed_atomic_m0.map.json')).items()}
J2=json.load(open(N+'_incidence_embed_literal_pair_m0.map.json'))
V0={i:(a,b,z) for i,w,a,b,z,*_ in (map(int,l.split()) for l in open(N+'_incidence_embed_atomic_m0.in').read().splitlines()[201:])}
live={i for i,w,c,m,u in (map(int,l.split()) for l in open(N+'_incidence_embed_literal_pair_m0.txt')) if u and c==196}

def linear(A,x):return xor(A[i] for i in bits(x))
GK=[list(map(int,l.split())) for l in open('strassen_nested_inner_output_kernel_m0.in').read().splitlines()[1:]]
I={tuple(sorted(g)):i for i,g in enumerate(G)}
perms=[[I[tuple(sorted((linear(k[:4],a),linear(k[4:],b),c) for a,b,c in g))] for g in G] for k in GK]
assert len(perms)==6 and all(sorted(p)==list(range(36)) for p in perms)
def trans(g,p,nd):return sum((p[(g>>(6*x)&63)-1]+1)<<(6*x) for x in range(2*nd+1))
D0=defaultdict(set);ns=0;C0=defaultdict(set);ref={}
for r in sorted(live):
 row,q,i,gates,cs,one,pairs=J2[r];assert 196 in cs and pairs
 _,B,_=V0[row];md=tuple(J[i][2])
 for g in gates:
  C0[q,g,md].update((p,t,B) for p,t in pairs);ref[q,g,md]=i
reps=[]
for (q,g,md),V in sorted(C0.items()):
 imgs={trans(g,p,len(md)) for p in perms}
 assert all(C0[q,h,md]==V for h in imgs)
 if g==min(imgs):reps.append((q,g,md,V))
print('exact literal gauge census',len(C0),'kernel orbits',len(reps),flush=True)
for q,g,md,V in reps:
  i=ref[q,g,md]
  L,Z,D=A[q]
  gg=unpack(i,g)
  O=(1<<len(L))-1
  for e,v in gg:O&=Z[e,v]
  for p,t,B in sorted(V):
   for j in bits(O&D[p]):
    _,a,b,H=L[j];r0,U=dyad(a)
    for k in bits(O&D[t]):
     _,c,d,I=L[k]
     J0=tuple(x&y for x,y in zip(H,I))
     if len({a,b,c,d})!=4 or not all(J0):continue
     s,V=dyad(c)
     if r0==s:
      allow=list(J0)
      for e,v in gg:allow[e]&=1<<v
      assert all(allow)
      if not any(v&~M[x^y] for v,x,y in zip(allow,U,V)):continue
     ns+=1;D0[(q,g,md)].add((p,t,*a,*c,B))
gn=Counter(q for q,g,m in D0)
print('exhaustive original anchor records',ns,'physical same-gauge rows',len(D0),'geometries',len(gn),'dedup',sum(map(len,D0.values())),flush=True)
with open(N+'_literal_code196_spokes_m0.in','w') as Out:
 for (q,g,md),P in sorted(D0.items()):
  f=Geom[q][:-1]
  assert all(q0 for j,q0 in enumerate(f) if j==0 or any(j in LL[m] for m in md))
  print(q,g,len(md),*md,*f,len(P),file=Out)
  for a in sorted(P):print(*a,file=Out)
