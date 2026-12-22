#!/usr/bin/env python3
"""Independent expansions and parity test on varied three-bank samples."""
import json
from pathlib import Path
P=Path(__file__).parent
n=legal=0
for line in (P/'zero_packet_exact_rank7_no_full_samples.log').read_text().splitlines():
 if not line.startswith('sample '):continue
 a,b,c,want,ob,*E=map(int,line.split()[1:])
 A=E[:a];B=E[a:a+b];C=E[a+b:];assert len(C)==c
 def integer(B,x):
  return tuple(sum((r>>i)&1 for j,r in enumerate(B) if x>>j&1) for i in range(7))
 pats=[[None]+[(r:=integer(V,x),tuple(t&1 for t in r)) for x in range(1,1<<len(V))] for V in (A,B,C)]
 wires={};count=0;bad=False
 for x in range(1,1<<a):
  fx,xm=pats[0][x]
  for y in range(1,1<<b):
   fy,ym=pats[1][y]
   xy=tuple(s*t for s,t in zip(xm,ym))
   if any(sum(s*(r>>i&1) for i,s in enumerate(xy))%2 for r in C):continue
   for z in range(1,1<<c):
    fz,zm=pats[2][z]
    if any(sum(s*t*(r>>i&1) for i,(s,t) in enumerate(zip(xm,zm)))%2 for r in B):continue
    if any(sum(s*t*(r>>i&1) for i,(s,t) in enumerate(zip(ym,zm)))%2 for r in A):continue
    s=sum(xx*yy*zz for xx,yy,zz in zip(fx,fy,fz));assert s%2==0
    q=sum(x<<(a*(b*k+j)) for j in range(b) for k in range(c) if y>>j&1 and z>>k&1)
    h=s//2%2;count+=1
    while q:
     i=q&-q
     if i not in wires: wires[i]=(q,h);break
     t,u=wires[i];q^=t;h^=u
    else:bad|=bool(h)
 assert count==want and bad==bool(ob),(line,count,bad)
 n+=1;legal+=count
R=dict(charts=n,legal_atoms=legal)
print(json.dumps(R,sort_keys=True))
(P/'zero_packet_exact_rank7_no_full_sample_check.json').write_text(json.dumps(R,indent=2)+'\n')
