"""Exact binary prefilter + rational replay of all pair-packet fusion closures."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a2017_KW25_binary_pin_frontier import enc,basis
from fmm_a1992_KW_rank153_F2_mod4_audit import rank

def main():
 p,F=next(load());Z=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));assert p==Z['source']
 P=Z['packets'];M=len(P)
 B=[[[F[g[i]][h]for i in Z['bases'][j][h][0]]for h in range(3)]for j,g in enumerate(P)]
 E=[[list(u for u in (sum((int(y)%2)<<k for k,y in v.items())for v in g))for g in pack]for pack in B]
 def test(I):
  Ve=[basis(v for q in I for v in E[q][h])for h in range(3)]
  Vq=[pivots(v for q in I for v in B[q][h])if len(I)>2 else None for h in range(3)]
  for k in range(M):
   if k in I:continue
   for h in range(3):
    d0=len(Ve[h])+len(E[k][h]);d=len(basis([v for j,v in Ve[h]]+E[k][h]))
    if d==d0 and (Vq[h]is None or len(Vq[h])==len(Ve[h])):continue
    if Vq[h]is None:Vq[h]=pivots(v for q in I for v in B[q][h])
    D=pivots([v for q in I for v in B[q][h]]+B[k][h])
    if len(D)<len(Vq[h])+len(B[k][h]):yield k,h
 def close(a,b):
  I={a,b};trace=[]
  while True:
   Z=list(test(I))
   if not Z:return sorted(I),trace
   I.update(k for k,h in Z);trace.append(Z)
 R=[];H=Counter()
 for i,j in combinations(range(M),2):
  V,Q=close(i,j);J=[len(P[k])for k in V];r=sum(J);H[len(V),r]+=1
  if len(V)>2:R.append(dict(pair=[i,j],packets=V,n=r,trace=Q))
 print('fusion distributions',sorted(H.items()),flush=True)
 with Path('FMM-A2054-KW-nonuniform-pair-fusion-result.json').open('x')as file:json.dump(dict(source=p,counts=[[list(k),v]for k,v in sorted(H.items())],nontrivial=R),file,indent=2)
if __name__=='__main__':main()
