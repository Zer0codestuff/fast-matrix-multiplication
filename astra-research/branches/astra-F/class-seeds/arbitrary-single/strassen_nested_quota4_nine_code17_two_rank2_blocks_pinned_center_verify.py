#!/usr/bin/env python3
import json,collections
from pathlib import Path
from strassen_nested_quota4_nine_code_sat import xor,bits,kron,echelon,reduce
P='strassen_nested_quota4_nine_code17_two_rank2_blocks_pinned_center_m0'
G=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'];F=[tuple(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()[:7]]
A={}
for l in open(P+'.in'):
 r=list(map(int,l.split())); k=(r[0],*r[11:14]);assert k not in A and r[14]==len(r[15:]);A[k]=set(r[15:])
B={}
for l in open(P+'.txt'):
 r=list(map(int,l.split()));k=tuple(r[:4]);assert k not in B;B[k]=set(r[4:])
assert A.keys()==B.keys() and len(A)==576 and sum(map(len,A.values()))==69432 and not any(B.values()) and 'incomplete 0' in Path(P+'.log').read_text()
D={};T=collections.Counter();R=collections.Counter();Y=[];A0={}
for i,j,h,k,c,*q in (list(map(int,l.split())) for l in open('strassen_nested_quota4_nine_triangle_network_rectangle3_m0.txt')):
 if c!=17 or not q:continue
 if i not in D:
  f=G[i][0];E=[e for e,u in enumerate(f) if u.bit_count()>=2];m=f[E[0]]|f[E[1]]|f[E[2]];p=list(bits(m));assert len(p)==3;J=[]
  for x in (kron(F[e][2],v) for e in range(7) for v in bits(f[e])):
   if len(echelon(J+[x]))>len(J):J.append(x)
  H=echelon(J);assert len(H)==5
  A1=[[reduce(H,kron(F[e][2],u))[1] for u in bits(f[e])] for e in E];U=0
  P0=[[reduce(H,kron(F[e][2],u))[1] for u in p[:2]] for e in E[:2]];S={}
  for w in range(32):
   if sum(sum((w&v).bit_count()%2 for v in q)>=2 for q in A1)>=2:U|=1<<w
   a,b=[sum(((w&v).bit_count()%2)<<j for j,v in enumerate(R)) for R in P0];S[w]=a|(b<<2)
  V={u for w,u in S.items() if not (U>>w&1) and u};assert len(V)==4 and len(echelon(V))==4
  D[i]=U,S
 U,S=D[i];A1=set();V=[];T[i]+=len(q)
 for z in q:
  W=sorted((z>>(5*r))&31 for r in range(4));H=sum(1<<p for p in W);assert H.bit_count()==4
  if H&U:A1.add(H);continue
  assert len(echelon(S[w] for w in W))>=3
  V.append(z)
 assert len(A1)==len(q)-len(V)
 if A1:A0[i,j,h,k]=A1
 R[i]+=len(V);Y.append((i,j,h,k,c,V))
assert A==A0
Path('strassen_nested_quota4_nine_triangle_network_tworank2free_m0.txt').write_text(''.join(' '.join(map(str,(*t,*V)))+'\n' for *t,V in Y))
print('all pinned physical-center charts',sum(map(len,A.values())),'verified negative; residual line-only domains',dict(sorted(R.items())),sum(R.values()))
