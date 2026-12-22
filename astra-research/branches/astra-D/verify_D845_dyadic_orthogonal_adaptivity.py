#!/usr/bin/env python3
"""Exact classification of dyadic 4-frame types and adaptive obstruction seed."""
from fractions import Fraction as Q
from itertools import product,combinations
from pathlib import Path
import json

def main():
 E=[tuple(Q(i==j)for j in range(4))for i in range(4)]
 V=E+[(Q(1,2),)+tuple(Q(s,2)for s in w)for w in product((1,-1),repeat=3)]
 F=[tuple(I)for I in combinations(range(12),4)if all(sum(x*y for x,y in zip(V[i],V[j]))==0 for i,j in combinations(I,2))]
 assert len(F)==3
 x=[1,1,0,0] # norm squared two; avoid sqrt(2) in the witness file
 heads=[]
 for W in F:
  e=sum(sum(a*b for a,b in zip(V[j],x))**4 for j in W)/4
  assert e==Q(1,2);heads.append(str(e))
 out=dict(dyadic_unit_lines=len(V),orthogonal_frames_up_to_row_sign_and_order=F,
          exact_fourth_energy_on_obstruction_seed=heads,seed=x,
          adaptive_real_worst_variance=str(Q(11,6)+(Q(1,4)+1)/3),
          adaptive_dyadic_worst_variance=str(Q(11,6)+(Q(1,2)+1)/3))
 Path('verify-D845-dyadic-orthogonal-adaptivity.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
if __name__=='__main__':main()
