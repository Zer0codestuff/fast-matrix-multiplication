#!/usr/bin/env python3
"""Independent closed-form diagnostics for the D682 guard/marker bank."""
from pathlib import Path
from itertools import product
import json
n=1<<20
b=1<<10
def support(leg,j,c):
 t,who=divmod(j,2)
 if leg<2 and who==leg:
  R=[{c} if c else set(), {c} if c!=1 else set(),{c} if c>1 else set(),
     {c-1} if c else set(),{c+1} if c+1<n else set(),{c-r for r in (1,2) if c>=r}]
  return R[t]
 off=(15,22,4)[leg]
 X={c} if c<n-off-t else set()
 if leg==2 and who and c==t+1:X.add(0)
 return X
def echelon(A,p):
 B={}
 for v in A:
  X=[x%p for x in v]
  for i in range(len(X)):
   x=X[i]
   if not x:continue
   if i not in B:B[i]=[y*pow(x,-1,p)%p for y in X];break
   X=[(a-x*z)%p for a,z in zip(X,B[i])]
 return len(B)
def examine(leg,p,k):
 cut=(15,22,4)[leg]
 D=sorted(set((list(range(1,7)) if leg==2 else [0,1,2,n-1])+[n-cut-i-1 for i in range(6)]))
 assert len(D)<=12
 T=[(c,[support(leg,j,c) for j in range(12)]) for c in D]
 rows=sorted({i for c,L in T for X in L for i in X})
 M=[[int(i in a) for a in L] for c,L in T for i in sorted(set().union(*L))]
 assert echelon(M,p)==12
 d=3*k+1
 # Use non-diagonal physical positions to ensure proof does not depend on identical row/column masks.
 rforbid={a//b for a in rows};cforbid={a%b for a in rows}
 R=[a for a in range(b) if a not in rforbid]
 C=[a for a in reversed(range(b)) if a not in cforbid]
 blocks={i:tuple(zip(R[j*d:(j+1)*d], C[j*d:(j+1)*d])) for j,i in enumerate([*rows,'u','v'])}
 assert all(len(q)==d for q in blocks.values())
 for X in (0,1):
  assert len({q[X] for L in blocks.values() for q in L})==d*len(blocks)
 assert {i*b+j for L in blocks.values() for i,j in L}.isdisjoint(rows)
 # Check symbol recovery, in addition to the affine injection calculation.
 D0=0
 for h in range(12):
  for j in range(h+1,12):
   for r in range(1,p):
    for s in range(1,p):
     for c,L in T:
      col={i:(r*int(i in L[h])+s*int(i in L[j]))%p for i in rows}
      hit=[i for i in rows if col[i]]
      if hit:
       Z={a:col[i] for i in hit for a in blocks[i]}
       assert len(Z)==len(hit)*d and all(Z.values())
       assert len({i for i,j in Z})==len({j for i,j in Z})==len(Z)
       D0+=1;break
     else:raise AssertionError((h,j,r,s))
 # Unit rank-band profiles, explicit formula rechecked.
 special=[n-1,n-1,n-2,n-1,n-1,n-1]
 P=[(special[t],n-22-t,n-4-t) if x==0 else (n-15-t,special[t],n-4-t) for x,t in product(range(2),range(6))]
 assert len(set(P))==12
 for perm in [(1,0,2),(2,0,1),(0,2,1),(1,2,0),(2,1,0)]:
  assert {tuple(w[i] for i in perm) for w in P}!=set(P)
 return {'diagnostic_columns':D,'marked_rows':rows,'guard_additive_marker_rank':d,'finite_two_guard_combinations':D0}
out={str(p):{str(k):[examine(leg,p,k) for leg in range(3)] for k in (2,4,8)} for p in (2,3,7)}
(Path(__file__).parent/'closed_diagnostics_result.json').write_text(json.dumps(out,indent=2)+'\n')
print('verified',27,'guard banks;',sum(x['finite_two_guard_combinations'] for f in out.values() for a in f.values() for x in a),'finite independent two-guard checks')
