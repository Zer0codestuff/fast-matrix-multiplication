#!/usr/bin/env python3
"""Check exact complete domain coverage and the affine-cap independence premise."""
from pathlib import Path
from collections import Counter
import json,re
from strassen_nested_quota3_nine_code_utility import xor,rank
N='strassen_nested_quota4_ten_d6_s12'
J=json.load(open(N+'_joint_gauge_embeddings_corrected_m0.map.json'))
J2=json.load(open(N+'_incidence_embed_literal_pair_m0.map.json'))
F=[list(map(int,l.split()))[:-1] for l in open('strassen_nested_quota3_corrected_geometry_d6_s12_distance_m0.txt')]
C0=[list(map(int,l.split()))[6:16] for l in open('strassen_nested_quota4_ten_complete_codes_m0.txt').read().splitlines()[1:]]
c=C0[196]
assert c==[4,4,5,5,6,7,8,9,10,11]
words=[3,12,*[(1<<0)|(1<<2)|(1<<i)|(1<<(i+1)) for i in (4,6,8)]]
assert all(xor(c[i] for i in range(10) if w>>i&1)==0 for w in words) and rank(words)==5
Fm=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')]
G=[list(zip(row[::3],row[1::3],row[2::3])) for row in Fm[8:]]
K=[list(map(int,l.split())) for l in open('strassen_nested_inner_output_kernel_m0.in').read().splitlines()[1:]]
def lin(a,x):return xor(a[j] for j in range(4) if x>>j&1)
GG={tuple(sorted(g)):i for i,g in enumerate(G)}
P=[[GG[tuple(sorted((lin(k[:4],x),lin(k[4:],y),z) for x,y,z in g))] for g in G] for k in K]
def tr(s,p,n):
 q=0
 for i in range(2*n+1):
  a=(s>>(6*i)&63)-1
  assert 0<=a<36
  q|=(p[a]+1)<<(6*i)
 return q
L={i for i,w,c,m,u in (map(int,l.split()) for l in open(N+'_incidence_embed_literal_pair_m0.txt')) if u and c==196}
D=set()
for i in L:
 r,q,j,gs,C,B,T=J2[i]
 assert 196 in C and T
 n=len(J[j][2])
 for g in gs:D.add((q,g,n))
A={}
for q,g,n in sorted(D):
 O={tr(g,p,n) for p in P}
 assert len(O)==6 and all((q,u,n) in D for u in O)
 if g==min(O):A[q,g]=n
assert len(A)==3960 and len(D)==23760 and len({q for q,g in A})==66
N0={}
with open(N+'_literal_code196_spokes_m0.in') as stream:
 for l in stream:
  q,g,n,*s=map(int,l.split())
  assert A[q,g]==n and s[n:n+7]==F[q] and (q,g) not in N0
  na=s[-1];assert na>0
  U=set()
  for j in range(na):
   p,t,a,b,c,d,B=map(int,next(stream).split())
   assert 0<p<t<64 and all(0<u<65536 for u in (a,b,c,d))
   row=(p,t,a,b,c,d,B);assert row not in U;U.add(row)
  N0[q,g]=na
assert set(N0)==set(A) and sum(N0.values())==625266
N1={};M=Counter();H=Counter()
for l in open(N+'_literal_code196_spokes_iso_m0.txt'):
 t,*s=l.split()
 if t=='match':
  q,g=map(int,s[:2]);assert (q,g) in N0;M[q,g]+=1
 else:
  assert t=='profile' and s[3]=='survivors' and s[5]=='rankhist'
  q,g,na=map(int,s[:3]);u=int(s[4]);h=list(map(int,s[6:]))
  assert sum(h)==N0[q,g]==na and u==sum(h[5:])==M[q,g] and (q,g) not in N1
  N1[q,g]=u;H.update(dict(enumerate(h)))
assert set(N1)==set(N0)
last=Path(N+'_literal_code196_spokes_iso_m0.log').read_text().splitlines()[0]
n,checks,maxrank,alive=map(int,re.findall(r' (?<!4)(\d+)(?: |$)',last))
assert alive==0 and maxrank==2 and H=={i:625266 if i==2 else 0 for i in range(7)}
assert n==sum(N0.values()) and maxrank==max(i for i,v in H.items() if v) and alive==sum(N1.values())
assert Path(N+'_literal_code196_spokes_iso_regression_m0.txt').read_text()==Path(N+'_literal_code196_spokes_fast_regression_m0.txt').read_text()
res={'geometry_orbits':66,'heavy_gauges':len(D),'common_kernel_orbits':len(A),'literal_anchor_rows':n,'checks':checks,'maximum_span':maxrank,'survivors':alive,'rank_histogram':H,'geometries_with_survivor':sorted({q for q,g in N1 if N1[q,g]})}
Path(N+'_literal_code196_spokes_verify_m0.json').write_text(json.dumps(res,indent=1)+'\n')
print(res)
