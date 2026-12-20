#!/usr/bin/env python3
import json,sys
from itertools import combinations
from pathlib import Path
D=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'];Z=json.load(open('strassen_nested_quota4_nine_code17_transverse_covarcuts_m0.words.json'));W=Z['transversals'];assert len(W)==8
K=[(i,j) for i,j in combinations(range(8),2) if (W[i]&W[j]).bit_count()==2];assert len(K)==24
on=set(map(int,sys.argv[1:]))
for l in Path('strassen_nested_quota3_minimal_rank2_rectangle_m0.in').read_text().splitlines():print(l)
for (i,a,b,c),L in Z['survivors']:
 if on and i not in on:continue
 f=D[i][0];E=[e for e,u in enumerate(f) if u.bit_count()>=2];assert len(E)==3
 assert all(len(q)==len(set(q))==8 for z,q in L)
 T={tuple(sorted((q[a],q[b]))) for z,q in L for a,b in K};m=0
 for x,y in T:m|=(1<<x)|(1<<y)
 print(i,*E,*f,a,b,c,m,len(T),*(32*a+b for a,b in sorted(T)))
