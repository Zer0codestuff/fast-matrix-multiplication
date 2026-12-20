#!/usr/bin/env python3
import json
from collections import defaultdict
N='strassen_nested_quota5_ten_d5_s11'
F=json.load(open(N+'_frontier_m0.json'))['remaining'];A=defaultdict(set)
for q,c in F:A[q].add(c)
c0={v[0]:v[7:17] for v in (list(map(int,l.split())) for l in open('strassen_nested_quota5_ten_complete_codes_m0.txt').read().splitlines()[1:])}
C=sorted(set().union(*A.values()));print(len(C))
for c in C:print(c,*c0[c])
D={i:(a,b,z) for i,w,a,b,z,*_ in (map(int,l.split()) for l in open(N+'_embeddings_m0.in').read().splitlines()[423:])}
Bad={c:[d for d,_ in B] for c,x,y,B,G in json.load(open(N+'_rect_shortening_m0.json'))}
R={}
for q,m,z,a,n,*_ in (map(int,l.split()) for l in open(N+'_rank3_gauge_atomic_m0.txt')):
 assert q not in R;R[q]=(z,a)
K={tuple(t[:6]):t[6:] for t in (list(map(int,l.split())) for l in open(N+'_highweight_tiles_m0.txt'))}
for q,w,mode,g,h,k,Z,A3,B,A5,A6,A7 in (map(int,l.split()) for l in open(N+'_joint_rank4_tiles_m0.txt')):
 assert all(not x&~y for x,y in zip((Z,A3,B,A5,A6,A7),K[q,w,mode,g,h,k]))
 a,b,z=D[q];za,aa=R[q]
 z&=Z&za;a&=A3&aa;b&=B
 assert z.bit_count()==1
 p=(z&-z).bit_length()-1
 for c in sorted(A[q]):
  L=Bad.get(c,[]) if q in (0,2,3,4) else []
  print(q,g,h,k,c,p,len(L),z,a,b,A5,A6,A7,*L)
