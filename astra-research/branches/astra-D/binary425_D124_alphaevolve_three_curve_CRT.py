from binary425_D122_alphaevolve_rational_curve_Q import exact
from pathlib import Path
import math,json
from flint import fmpz_poly
P=[101,103,107];M=math.prod(P)
Q=[M//p*pow(M//p,-1,p)for p in P]
def crt(A):
 m=sum(c*u for c,u in zip(A,Q))%M
 return m if m<=M//2 else m-M
A=[json.loads(Path(f'binary425-D120-rational-curves-p{p}.json').read_bytes())['curves'] for p in P]
R=[]
for j in range(len(A[0])):
 w=A[0][j]['direction'];assert all(J[j]['direction']==w and J[j]['full_exact_error_count']==0 for J in A)
 V=[J[j]['factors']for J in A];Z=[]
 for triples in zip(*V):
    K=[]
    for group in zip(*triples):
      n=max(map(len,group));K.append([crt([q[i]if i<len(q)else 0 for q in group])for i in range(n)])
    assert K[1][0]==1
    Z.append((fmpz_poly(K[0]),fmpz_poly(K[1])))
 e,d=exact(Z)
 print(w,'bytes',max(abs(int(x))for uv in Z for u in uv for x in u.coeffs()),'den degree',d,'errors',e,flush=True)
 if not e:
    R.append({'direction':w,'target_shape':[2,4,5],'entry_normalization_divide_every_factor_by':2,'common_denominator_degree':d,'factors':[([int(x)for x in u.coeffs()],[int(x)for x in v.coeffs()])for u,v in Z]})
Path('binary425-D124-three-curves-exact-Q.json').write_text(json.dumps({'curves':R},separators=(',',':'))+'\n')
