"""Independent bit-weight audit of compact selectors plus full small-ring realization."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
from math import gcd,isqrt
import json,gzip,hashlib,sys
P=Path(__file__).parent

def verifier(row):
 p,m,n,B,C=row['prime'],row['hadamard_order'],row['context_count'],row['subgroup_generators'],row['binary_columns'];A={}
 for x in B:
  y=x
  while y:
   t=y&-y
   if t in A:y^=A[t]
   else:A[t]=y;break
  assert y
 def reduct(x):
  y=x
  for t in sorted(A):
   if t&y:y^=A[t]
  return y
 h=m&-m;assert h in (4,8) and m//h==p and all(p%d for d in range(2,isqrt(p)+1))
 assert all((u^v).bit_count()*2==m for u,v in combinations(C,2));assert len(C)==m
 assert all(x.bit_count()%(h//2)==0 for x in C)
 if h==8:assert all((u&v).bit_count()%2==0 for u,v in combinations(C,2))
 assert all(reduct(x) in set(reduct(y)for y in C)for x in C)
 S=[z for z in C if reduct(z)==0 and {u^z for u in C}==set(C)];assert S==row['stabilizer']
 assert len(S)*n==2**len(B) and n%p!=0
 counts=Counter(map(reduct,C));assert sorted(x//len(S)for x in counts.values())==row['coset_ray_multiplicities']
 assert all(x%(len(S)*p)==0 for x in counts.values());assert row['calls']*p==m*n
 return dict(prime=p,weight_identities=m*(m-1)//2,subgroup_rank=len(B),projector_denominator=p,calls=row['calls'])

def small():
 J=json.loads((P/'prime3.json').read_text());m,n=J['m'],J['n'];R=J['rays'];U=J['out'];V=J['in_'];K=J['calls_by_ray_and_context'];B=J['contexts'];d=J['projector_denominator'];assert (m,n,d)==(12,256,3)
 cnt=Counter((k,j)for k,L in K for j in L);assert all(len(L)==3 for _,L in K)and set(cnt.values())=={1};assert set(cnt)=={(r,j)for j,L in enumerate(B)for r in L};assert len(K)==1024
 for z in B:
  assert all(len(s)==m for s in U+V)
  for i,j in product(range(m),repeat=2):assert sum(U[r][i]*V[r][j]for r in z)==d*int(i==j)
 # Emit contained exact factors in the FMMQ1 format, from the independently checked wrappers.
 def vec(t):z=[(i,x)for i,x in t if x];return ' '.join(map(str,[len(z),*(n for p in z for n in p)]))
 out=[f'FMMQ1 {m} {n} 1 {m*n}']
 for r,C in K:
  for q in C:out.append(f'1 {d} {vec((i*n+q,v)for i,v in enumerate(V[r]))} 1 {q} 1 {vec(enumerate(U[r]))}')
 raw=('\n'.join(out)+'\n').encode()
 if len(sys.argv)>1:Path(sys.argv[1]).write_bytes(gzip.compress(raw,mtime=0))
 return dict(rational_tensor_coefficients=(m*n)*n*m,projector_equalities=m*m*n,whole_calls=len(K),uncompressed_sha256=hashlib.sha256(raw).hexdigest())

if __name__=='__main__':print(json.dumps(dict(selectors=[verifier(row)for row in json.loads((P/'atlas.json').read_text())],small_exact=small()),indent=2))
