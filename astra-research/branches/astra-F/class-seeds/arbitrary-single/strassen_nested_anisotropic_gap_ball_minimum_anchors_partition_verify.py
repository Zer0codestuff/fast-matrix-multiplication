#!/usr/bin/env python3
"""Independent exact guard via forbidden triples and the Cartesian 2+2 family."""
from itertools import combinations
from collections import Counter
from pathlib import Path
D=Path('.')
P16=[0,1,4,13,20,23,25,26,28,29,30,32,41,44,45,46]
P=sum(1<<j for j in P16)
for l in (D/'strassen_nested_anisotropic_gap_ball_minimum_anchors_m0.in').open():
 name,W,F,n,*q=l.split();W,F,n=map(int,(W,F,n));E=[tuple(map(int,t)) for t in zip(q[::2],q[1::2],strict=True)];assert len(E)==n and F==0
 Q=W^P;assert not(P&~W) and P.bit_count()==Q.bit_count()==16
 assert all(min(2,(r&P).bit_count())+min(2,(r&Q).bit_count())<=b for r,b in E)
 for H in (P,Q):
  H0=[1<<j for j in range(48) if H>>j&1]
  for i,j,k in combinations(H0,3):
   x=i|j|k;assert any((x&r).bit_count()>b for r,b in E)
 print(name,'2+2 necessary and sufficient for this graph proof, 14400 maximal choices')
