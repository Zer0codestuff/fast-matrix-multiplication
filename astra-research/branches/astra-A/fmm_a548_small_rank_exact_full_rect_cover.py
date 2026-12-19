from itertools import product,combinations
from collections import defaultdict
from fmm_a498_exact_offdiagonal_grade_lifts import word,ix
from fmm_a495_native_escape_depth_two_three_independent import eliminate,normal

def xor(xs):
 c=0
 for x in xs:c^=x
 return c

def cover(T,D,limit,cap):
 k=max(range(3),key=lambda j:D[j]);i,j=[p for p in range(3)if p!=k];
 R=[xor(word(z[i],z[j],D[i])for z in T if z[k]>>t&1)for t in range(D[k])];B=eliminate(R);r=len(B);q=limit-r
 if q<0:return 'unsat'
 if limit>=D[i]*D[j]:return 'sat'
 if max(D[i],D[j])>5:return 'incomplete'
 A=defaultdict(list)
 for u,w in product(range(1,1<<D[i]),range(1,1<<D[j])):
  x=word(u,w,D[i]);A[normal(x,B)].append(x)
 Z=sorted(set(A)-{0})
 for j0,base in enumerate(combinations(Z,q)):
  if j0>=cap:return 'incomplete'
  L={0};bad=False
  for x in base:
   if x in L:bad=True;break
   L|={x^y for y in L}
  if bad:continue
  S=[x for y in L for x in A.get(y,[])];
  if len(S)>=limit and len(eliminate(S))==limit:return 'sat'
 return 'unsat'
