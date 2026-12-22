#!/usr/bin/env python3
from itertools import product
from collections import Counter
import json
from pathlib import Path
K=range(64); q=4
def solve(a,b):
    s=0
    while b:
        if b&1:s^=a
        a<<=1
        if a&64:a^=0b1000011
        b>>=1
    return s
M=[[solve(a,b) for b in K] for a in K]
P=lambda a:M[M[a][a]][M[a][a]]
Pq=[P(a) for a in K]
Pq2=[P(P(a)) for a in K]
F=[a for a in K if P(a)==a]
assert len(F)==4
N=lambda a:M[M[a][Pq[a]]][Pq2[a]]
c=next(a for a in K[1:] if N(a)!=1)
Phi=[[M[a][x]^M[M[c][Pq[a]]][Pq2[x]] for x in K] for a in K]
assert all(Phi[a][x] for a,x in product(K[1:],repeat=2))
cs=Phi[1][1]
Kcorr=tuple(M[cs][a] for a in F)
L=sorted({min(a^b for b in F) for a in K})
R=sorted({min(a^b for b in Kcorr) for a in K})
E=set()
AC=Counter();XC=Counter();tn=0
for a0,x0,g in product(L,L,R):
    lines={};pts={}
    for u,v in product(F,repeat=2):
        lines[u,v]=(a0^u,g^M[v][cs]^Phi[u][x0])
        pts[u,v]=(x0^u,g^M[v][cs]^Phi[a0][x0]^Phi[a0][u])
    AC.update(lines.values());XC.update(pts.values());tn+=1
    for (a0l,b0l),(x0l,y0l) in product(lines,pts):
        a,b=lines[a0l,b0l];x,y=pts[x0l,y0l]
        want=(y0l^b0l^M[a0l][x0l])==0
        assert (y^Phi[a][x]^b)==M[cs][y0l^b0l^M[a0l][x0l]]
        if want:
            assert (a,x,b) not in E
            E.add((a,x,b))
assert len(E)==64**3
assert len(AC)==len(XC)==4096 and set(AC.values())==set(XC.values())=={16}
out=dict(q=q,Q=64,nonzero_Phi_pairs=63**2,c=c,norm=N(c),verified_physical_edges=len(E),tiles=tn,endpoint_copies=16)
Path(__file__).with_name('RR-BILINEAR-INCIDENCE-TILING-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))

