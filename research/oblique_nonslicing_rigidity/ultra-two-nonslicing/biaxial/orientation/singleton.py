"""Exact integer factors in both allowed orientations of the binary singleton."""
from pathlib import Path
import json
from unit_oriented import make,emit
P=Path(__file__).parent

def lifted(m,n,p):
 J,T=make(m,p,[2]*(m*p//2));assert (m*p)%2==0
 F=[]
 for h in range(n):
  for U,V,W in T:F.append(({i*n+h:a for i,a in U.items()},{h*p+j:b for j,b in V.items()},W))
 j=dict(shape=[m,n,p],whole_calls=n*J['calls'],nonsandwich_base=J['nonsandwich_calls_mod2'])
 j['raw_sha256']=emit(j,F,P/f'{m}x{n}x{p}_m{len(F)}_Z_arbitrary_output.txt.gz');return j

if __name__=='__main__':print(json.dumps(dict(original_target=[4,9,2],original_primitive=[1,2,1],binary_forbidden_original_axis=2,scalar_product_count_unchanged=True,allowed_explicit=[lifted(2,4,9),lifted(4,2,9)]),indent=2))
