#!/usr/bin/env python3
"""Independent physical projection assembly, keyed gauge coverage, and final proof census."""
from pathlib import Path
from collections import Counter
import json,re
from strassen_nested_quota3_nine_code_utility import xor,bits
Q='strassen_nested_quota4_ten_d6_s13_'
S=Path(Q+'projection_audit_m0.txt').read_text().splitlines()
F=[list(map(int,l.split())) for l in Path('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read_text().splitlines()[:7]]
LL=((0,1,5),(0,2,3),(0,4,6))
D={}
def dy(u,v):
 return xor(v<<(16*j) for j in bits(u))
def project(A,L,R):
 # Assemble each of the 64 coordinates directly using 16-bit covectors.
 L=[u<<(4*j) for u in L for j in range(4)]
 R=[u<<(4*j) for u in R for j in range(4)]
 return sum((sum(((A>>(16*i)&r).bit_count()%2) for i in bits(l))%2)<<(8*a+b)
     for a,l in enumerate(L) for b,r in enumerate(R))
for t in S[:18]:
 _,*u=t.split();mode,j,l,m,p,q,*z=map(int,u)
 assert len(z)==48 and (mode,j) not in D
 D[mode,j]=((l,m),(p,q))
 for k,v in enumerate(LL[mode]):
  A,B,_=F[v]
  for y in range(16):
   i,j0=divmod(y,4)
   assert project(dy(A<<(4*i),B<<(4*j0)),(l,m),(p,q))==z[16*k+y]
assert len(D)==18
N=Counter()
for line in S[18:]:
 t,*u=line.split();assert t=='target'
 i,j,mode,a,b,c,d,*z=map(int,u);assert j==N[i];N[i]+=1
 assert all(project(dy(a,b)^dy(c,d),*D[mode,v])==z[v] for v in range(6))
assert N=={12:225,13:225}
A={i:w for i,w in [(12,54),(13,108)]}
M=json.load(open(Q+'joint_gauge_embeddings_m0.map.json'))
I={i for i,*_ in M};assert I=={8,10,11,12,13}
W=Counter(x[0] for x in M);assert all(w==216 for w in W.values())
Z=Counter()
for l in open(Q+'joint_gauge_embeddings_corrected_m0.txt'):
 i,w,c,m,u=map(int,l.split())
 if u:Z[M[i][0],c]+=1
assert Z=={(12,196):216,(13,196):216}
T=json.load(open(Q+'pair_join_m0.json'));assert len(T)==2
J={}
for line in open(Q+'anchored_spokes_m0.txt'):
 t=line.split();assert t[0]=='profile' and t[3:6]==['survivors','0','rankhist']
 i,n=map(int,t[1:3]);h=list(map(int,t[6:]));assert len(h)==7 and [j for j,v in enumerate(h) if v]==[2]
 J[i]=(n,h[2])
for (f,c,L),i in zip(T,(12,13)):
 assert c=={'attempts':441,'factor_distinct':441,'common_all_gauge':225,'distinct_classes':225}
 E=[j for j,v in enumerate(f) if v]
 assert J[i]==(len(L),sum(__import__('math').prod(g[j].bit_count() for j in E) for p,q,u,v,g,t in L))
print('864 exact independently assembled elementary tile images, 2700 anchored targets; two final geometries, 450 anchor pairs and',sum(v[1] for v in J.values()),'actual common heavy gauge cases, all rank2')

def pos(name):
 return {tuple(map(int,l.split()[:3])) for l in open(Q+name) if l.strip().endswith(' 1')}
before=pos('embeddings_m0.txt'); after=pos('embeddings_corrected_m0.txt')
assert len(before)==54 and len(after)==48 and after<before
assert pos('joint_gauge_embeddings_m0.txt')==pos('joint_gauge_embeddings_corrected_m0.txt')
print('Width correction: coarse 54→48 no new cells; all 432 exact gauge/code rows reproduced.')
