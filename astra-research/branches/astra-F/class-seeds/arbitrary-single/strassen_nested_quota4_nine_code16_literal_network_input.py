#!/usr/bin/env python3
import json,sys
from pathlib import Path
D=json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'];S={(i,c) for i,c,w in json.load(open('strassen_nested_quota4_nine_tiled_live_m0.json'))['cells']}
s=sys.argv[1] if len(sys.argv)>1 else 'fourleaf_c16'
where=set(map(int,sys.argv[2:]))
for i,j,h,k,c,*q in (list(map(int,l.split())) for l in open(f'strassen_nested_quota4_nine_triangle_network_{s}_m0.txt')):
 if c!=16 or not q or (i,c) not in S or (where and i not in where):continue
 f=D[i][0];E=[e for e,u in enumerate(f) if u.bit_count()>=2];assert len(E)==3
 print(i,*E,*f,j,h,k,len(q),*q)
