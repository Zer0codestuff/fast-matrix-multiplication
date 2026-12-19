"""Check every supported characteristic spectrum and simultaneous 2/3 border parameters."""
from pathlib import Path
from itertools import combinations
from math import prod,gcd
import json
P=Path(__file__).parent

def select(ids,A):
 B=prod(ids);primitives=[];M=1;N=1
 for p in ids:
  m,n=A[p];R=B//p
  # Add blocks of p ordinary contracted indices until n'=1 mod all other selected primes.
  k=(1-n)*pow(p,-1,R)%R if R>1 else 0
  n+=p*k;assert gcd(n,B)==1
  primitives.append([p,m,n,k]);N*=n;M*=m
 assert M%B==0 and gcd(N,B)==1
 r=(-pow(N,-1,B))%B;assert r>=1;N*=r;L=M*N//B
 assert (N+1)%B==0 and M*((N+B-1)//B)==L+M//B
 return dict(forbidden=ids,m=M,inner=N,leaf_inner=B,exact_good=L,coordinate_exact_bad=L+M//B,added_rational_blocks=primitives,copy_multiplier=r)

if __name__=='__main__':
 J=json.loads((P/'atlas.json').read_text());A={z['prime']:(z['hadamard_order'],z['context_count'])for z in J};A[2]=(4,9)
 U=[]
 for n in range(1,len(A)+1):
  for Q in combinations(sorted(A),n):U.append(select(Q,A))
 # A particularly small simultaneous border instance, not the generic padding algorithm's output.
 m=4*12;n=(9+2)*(256+3);b=6;assert n==2849 and n%b==b-1
 L=m*n//b;assert L==22792 and L+m//b==22800
 print(json.dumps(dict(subset_spectra=len(U),exact_fields='outside selected characteristics',sharp_projection_denominator_rule=True,all_two_three=dict(shape=[m,n,1],primitive=[1,b,1],border_all_fields=L,exact_bad_between=[L+1,L+m//b],bad_coordinate_exact=L+m//b),examples=[u for u in U if u['forbidden']in ((2,),(3,),(2,3),tuple(sorted(A)))]),indent=2))
