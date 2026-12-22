#!/usr/bin/env python3
"""Replay base automorphisms and disjoint arithmetic obstruction supports."""
from pathlib import Path
from itertools import combinations,product
from sympy import Matrix
from fractions import Fraction as Q
import hashlib,json
from verify_D823_DPS48_stochastic_rounding_variance import load

def main():
 P=Path('verify-D892-DPS48-five-parameter-2adic-obstruction.json')
 J=Path('verify-D888-DPS48-five-parameter-flag-germ.json')
 files=sorted(Path('.').glob('scout-D882-DPS48-axis-reflection-*json'))
 T=[[Matrix(4,4,[Q(u)for u in t])for t in row]for row in load()]
 I=tuple(range(48));generators=[]
 for f in files:
  R=json.loads(f.read_bytes());s=R['orientation'];assert s==[1,0,2] and R['transpose_each']
  p=tuple(R['term_permutation']);assert set(p)==set(I)
  M=[Matrix(4,4,list(map(Q,L)))for L in R['physical_gauges']];N=[A.inv()for A in M]
  C=[[Q(x)for x in r]for r in R['atom_factor_ratios']]
  for i in I:
   assert C[i][0]*C[i][1]*C[i][2]==1
   for a in range(3):assert M[a]*T[i][s[a]].T*N[(a+1)%3]==C[i][a]*T[p[i]][a]
  generators.append((str(f),hashlib.sha256(f.read_bytes()).hexdigest(),p))
 G={(I,0):[]};Q0=[(I,0)]
 for g,a in Q0:
  for i,(_,_,v) in enumerate(generators):
   h=tuple(v[j] for j in g);b=a^1
   if (h,b) not in G:
    G[h,b]=G[g,a]+[i];Q0.append((h,b))
 B0=[32,37,41,42]
 S={}
 for (p,a),v in G.items():
  e=tuple(sorted(p[i] for i in B0))
  S.setdefault(e,v)
 assert len(G)==64 and len(S)==32
 V=set(sum(S,()));assert V==set(range(32,48))
 def span(a):
  return len(set(sum(a,())))==4*len(a)
 X=next(X for X in combinations(sorted(S),4)if span(X))
 doc=dict(obstruction_sha=hashlib.sha256(P.read_bytes()).hexdigest(),
     exact_flag_germ_sha=hashlib.sha256(J.read_bytes()).hexdigest(),axis_reflection_generators=[q[:2]for q in generators],
     exact_factor_entries=len(files)*2304,permutation_and_axis_group_order=len(G),
     obstruction_supports=[(x,v)for x,v in sorted(S.items())],disjoint_cover=[(x,S[x])for x in X],
     vertex_cover_lower=4)
 st=json.dumps(doc,indent=2)+'\n';Path('verify-D893-DPS48-nonintegral-atom-orbit.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),X)
if __name__=='__main__':main()
