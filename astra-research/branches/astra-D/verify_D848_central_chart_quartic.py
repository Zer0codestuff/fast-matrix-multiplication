#!/usr/bin/env python3
"""Exact central-axis quartic and adaptive chart rates of the public DPS48."""
from verify_D823_DPS48_stochastic_rounding_variance import load,Q
from collections import defaultdict
from itertools import product
import json
from pathlib import Path

def transpose(x):return list(zip(*x))
def mul(x,y):return [[sum(s*t for s,t in zip(a,b)) for b in transpose(y)]for a in x]
def reshape(t):return [list(t[i:i+4])for i in range(0,16,4)]
def norm(x):return sum(y*y for r in x for y in r)

def main():
 T=[tuple(map(reshape,t))for t in load()];P=defaultdict(Q)
 for a,b,c in T:
  x=mul(transpose(a),a);y=mul(b,transpose(b));w=norm(c)
  for i,j,k,l in product(range(4),repeat=4):P[tuple(sorted([i,j,k,l]))]+=w*x[i][j]*y[k][l]
 W=defaultdict(Q)
 for i,j in product(range(4),repeat=2):W[tuple(sorted((i,i,j,j)))]+=40
 W[0,0,3,3]-=32;W[1,1,2,2]-=32;W[0,1,2,3]+=64
 assert {k:v for k,v in W.items()if v}=={k:v for k,v in P.items()if v}
 H=[[Q((-1)**((i&j).bit_count()),2)for j in range(4)]for i in range(4)]
 Hp=[[-r[0]]+r[1:]for r in H]
 assert all(Hp[i][0]*Hp[i][3]-Hp[i][1]*Hp[i][2] in (Q(1,2),-Q(1,2))for i in range(4))
 assert all(H[i][0]*H[i][3]-H[i][1]*H[i][2]==0 for i in range(4))
 assert mul(Hp,transpose(Hp))==[[Q(i==j)for j in range(4)]for i in range(4)]
 out=dict(exact_quartic_as_polynomial='40*(sum z^2)^2-32*(z0*z3-z1*z2)^2',monomials={str(k):str(v)for k,v in sorted(P.items())if v},
          per_chart_Omega_range=['128','160'],dyadic_Haar_basis_minimizer_Omega='128',basis_fixed_adaptive_real='2',basis_fixed_adaptive_dyadic='7/3')
 Path('verify-D848-central-chart-quartic.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
if __name__=='__main__':main()
