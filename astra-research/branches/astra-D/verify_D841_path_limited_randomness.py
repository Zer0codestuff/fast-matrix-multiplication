#!/usr/bin/env python3
"""Small exact Vandermonde/path-marginal checks (not statistical tests)."""
from fractions import Fraction
from itertools import product,combinations
from pathlib import Path
import json
from sympy import Poly, symbols

def main():
 p=5;labels=tuple(range(4));d=3
 iid=list(product(range(p),repeat=len(labels)))
 gen=[tuple(sum(a*j**i for i,a in enumerate(c))%p for j in labels)for c in product(range(p),repeat=d)]
 for I in combinations(labels,d):assert len({tuple(v[i]for i in I)for v in gen})==p**d
 # Toy ancestor-only variance-envelope sum for a tree with two depth-3 branches sharing the root.
 def envelope(v):
  a,b,c,d=v
  return (a+1)*((b+1)*(c+1)+(d+1))+(a+2)*(b+d+1)
 E0=Fraction(sum(map(envelope,iid)),len(iid));E1=Fraction(sum(map(envelope,gen)),len(gen));assert E0==E1
 def nonlinear(v):return (-v[0]+3*v[1]-3*v[2]+v[3])%p==0
 p0=Fraction(sum(map(nonlinear,iid)),len(iid));p1=Fraction(sum(map(nonlinear,gen)),len(gen));assert p0==Fraction(1,5) and p1==1
 x=symbols('x');assert Poly(x**21+x**2+1,x,modulus=2).is_irreducible
 assert Poly(x**8+x**2-1,x,modulus=3).is_irreducible
 N=4**3; nodes=sum(48**j for j in range(3));assert nodes==2353
 out=dict(example_N=N,tree_internal_nodes=nodes,degree=2,binary_degrees=21,ternary_degree=8,
          exact_mean_toy_path_envelope=str(E0),countercheck_nonpath_event_iid=str(p0),countercheck_nonpath_event_limited=str(p1),
          uniformly_sampled_binary_coeff_bits=63,expected_ternary_coeff_sampling_bits=str(Fraction(3*13*8192,6561)),
          ternary_sampling='reject integers >=6561 from 13-bit draws')
 Path('verify-D841-path-limited-randomness.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True)
if __name__=='__main__':main()
