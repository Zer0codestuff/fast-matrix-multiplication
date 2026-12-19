"""All rational isolated rank-one/two values of the very small raw pair pencils, exact gcd/minors."""
from itertools import combinations,permutations
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from sympy import symbols,Poly,QQ
import json,sys,time
from audit_D57_common_group_missing_axis import Q,A,D,groups,S
x=symbols('x')
menu={F(-3),F(-2),F(-1),F(-1,2),F(1,2),F(1),F(2),F(3)}

def poly_det(U,V,I,J):
 k=len(I);d=[0]*(k+1)
 for p in permutations(range(k)):
  sign=-1 if sum(p[i]>p[j]for i in range(k)for j in range(i+1,k))%2 else 1
  a=[sign]
  for i,q in enumerate(p):
   t,z=I[i],J[q];u=U.get((t,z),0);v=-V.get((t,z),0);s=[0]*(len(a)+1)
   for h,w in enumerate(a):s[h]+=w*u;s[h+1]+=w*v
   a=s
  for h,y in enumerate(a):d[h]+=y
 return Poly.from_list(d[::-1],x,domain=QQ)

def classify(U,V,n,m,r):
 q=None;k=r+1;checks=0
 for I in combinations(range(n),k):
  for J in combinations(range(m),k):
   a=poly_det(U,V,I,J);checks+=1
   if a.is_zero:continue
   q=a if q is None else q.gcd(a)
   if q.degree()==0:return False,[],checks
 if q is None:return True,[],checks
 return False,[F(str(z))for z in q.ground_roots()],checks

if __name__=='__main__':
 t=time.time();R=[]
 for n,m,leg,side in ((2,7,2,'left'),(4,7,1,'right')):
  O=[{(j,i):x for (i,j),x in r[2].items()}if leg==2 else r[1]for r in A]
  for g,(i,j) in enumerate(groups):
   for r in range(1,3):
    entire,isolated,n0=classify(O[i],O[j],n,m,r);R.append(dict(group=g,terms=[i,j],side=side,rank_bound=r,generic_pencil=entire,isolated_rational=list(map(str,isolated)),new_nonzero_values=list(map(str,sorted(set(isolated)-menu-{F(0)}))),minors_checked=n0))
 C=Counter((z['side'],z['rank_bound'],z['generic_pencil'])for z in R);N=[z for z in R if z['new_nonzero_values']]
 X=dict(scope='exact complete finite rational roots of simultaneous raw pencil minors; generically-low pencils classified separately (their full continua are not exhaustively sampled)',source=S['file'],menu=list(map(str,sorted(menu))),new_entries=N,generic_summary=sorted((k,n)for k,n in C.items()),pencils=R,elapsed=time.time()-t)
 (D/'audit_D74_F37_isolated_pencil_parameters_result.json').write_text(json.dumps(X,indent=2)+'\n');print({k:v for k,v in X.items()if k!='pencils'},flush=True)
