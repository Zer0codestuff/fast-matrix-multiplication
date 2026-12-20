#!/usr/bin/env python3
"""Necessary raw rank-two span for q3,k10, exterior coefficient rank five."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
from strassen_nested_quota4_nine_code_sat import kron,echelon,bits,reduce,xor
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read().splitlines()[:7]]
ANS=[]
for i,l in enumerate(open('strassen_nested_quota3_ten_d5_raw_rank2_m0.txt')):
 v=list(map(int,l.split()));f=v[:7];w=v[7];R=set(v[8:])-{0}
 O=[kron(D[e][2],p) for e in range(7) for p in bits(f[e])];assert len(O)==11
 H=[]
 for x in O:
  if len(echelon(H+[x]))>len(H):H.append(x)
 B=echelon(H);assert len(B)==5
 C=[reduce(B,x)[1] for x in O]
 E={sum((((x&y).bit_count()%2)<<j) for j,y in enumerate(C)) for x in range(32)}
 assert len(E)==32 and all(u.bit_count()!=1 for u in E)
 S=echelon(E);Q={reduce(S,x)[0] for x in range(2048)};assert len(Q)==64
 bad={reduce(S,1<<i)[0] for i in range(11)};assert 0 not in bad
 allowed=Q-bad-{0};N={frozenset((a,b,a^b)) for a,b in combinations(sorted(allowed),2) if a^b in allowed}
 R0={u:{x for x in R if reduce(S,x)[0]==u} for u in Q};hist=Counter();survive=[]
 for ns in sorted(N,key=lambda x:sorted(x)):
  C0=set().union(*(R0[x] for x in (*ns,0)))
  rank0=len(echelon(C0));hist[rank0]+=1
  if rank0>=3:survive.append((sorted(ns),rank0,len(C0)))
 print(i,w,'raw patterns',len(R),'allowed extensions',len(N),'r2 hist',dict(sorted(hist.items())),'survive',len(survive),flush=True)
 ANS.append((f,w,len(R),len(N),hist,survive))
assert len(ANS)==6
Path('strassen_nested_quota3_ten_d5_augmented_rank2_m0.json').write_text(json.dumps(ANS,separators=(',',':'))+'\n')
