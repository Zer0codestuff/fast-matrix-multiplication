"""Finite exact obstruction to the separate ray menu, even allowing every positive integer generic node."""
from pathlib import Path
from functools import lru_cache as memo
from itertools import product
from sympy import Matrix,eye,Poly,Symbol
from audit_D38_multilevel_mixedcell_counterexample import closure,null,prim,ray
from audit_D38_multilevel_outer_flags import nth_intersections,canonical
from audit_D38_multilevel_frontier import data
import json

def solve(row,V):
 Xs={ray(x)for x in row if any(x)};t=Symbol('t')
 polys=[]
 for X in V:
  A=[prim(tuple(Matrix([q])))for q in X]
  W=Matrix([sum(x[j]*t**k for k,x in enumerate(A))for j in range(3)])
  polys.append(W)
  Xs.update(ray(z)for z in A)
 polys.append(Matrix([t*t,t,1])) # full-space reversed standard Vandermonde
 @memo(None)
 def has(H):
  B=null(H,3)
  for X in Xs:
   if all(sum(a*b for a,b in zip(u,X,strict=True))==0 for u in B):return True
  if not H:return False
  for Q in polys:
   M=[(Matrix([u])*Q)[0]for u in B];M=[x for x in M if x]
   if not M:return True
   A=Poly(M[0],t)
   for r in A.ground_roots():
    if r.is_integer and r>0 and all(x.subs(t,r)==0 for x in M):return True
  return False
 return has

def possible(T,C):
 T0=len(T);L,Li,upL=nth_intersections([q[0].T for q in T],3)
 R,Ri,upR=nth_intersections([q[2]for q in T],3)
 @memo(None)
 def pairs(r,z):
  return [(i,j)for i,u in enumerate(L)for j,v in enumerate(R)if u|v|z==u|v and Li[i].cols>=r and Ri[j].cols>=r and (Li[i].T*Ri[j]).rank()>=r]
 A=[list(zip(*z[0].tolist()))for z in T];S=[list(map(tuple,z[2].tolist()))for z in T]
 G=[v for V in A+S for v in V]+eye(3).tolist()
 AR=closure([null(a,3)for a in A],3,True)+closure(S,3,False);AR.append(tuple(map(tuple,eye(3).tolist())))
 has=solve(G,AR)
 @memo(None)
 def rowspaces(a,b,c,d):
  # A1, A1^⊥ conditions needn't be exact here; these are only necessary memberships.
  X1=Li[a];X2=Li[c];Y1=Ri[b];Y2=Ri[d];H1=tuple(map(tuple,X1.T.tolist()))
  H2=tuple(map(tuple,X2.T.tolist()))
  H3=tuple(map(tuple,eye(3).tolist()))
  if Y1.cols==1:H2=tuple(null(null(H2,3)+[tuple(Y1[:,0])],3))
  if Y2.cols==2:H3=tuple(null(tuple(map(tuple,Y2.T.tolist())),3))
  return tuple(canonical(q,3)for q in (H1,H2,H3))
 Z=[]
 for rec in C:
  u,v=rec['masks'];paths=[(a,b,c,d)for a,b in pairs(1,u)for c,d in pairs(2,v)if c in upL[a] and d in upR[b]]
  assert paths
  unresolved=[];covered={}
  for ij in paths:
   H=rowspaces(*ij);K=[j for j,h in enumerate(H)if not has(h)]
   if K:
    h=H[K[0]];key=str((K[0],h));covered[key]=covered.get(key,0)+1
   else:unresolved.append(ij)
  X={**rec,'ambient_paths':len(paths),'paths_surviving_necessary_rowspaces':len(unresolved),'killed':covered}
  Z.append(X)
 return Z

def run():
 J=json.loads(Path('audit_D38_public_separate_menu_result.json').read_text())
 D,_=data('audit_D38_multilevel_outer_flags_full_p3_results.json');Q=[]
 for X in J:
  i=X['source_id'];j=X['axis'];C=X['missing_profiles']
  if not C:continue
  _,T,_=D[i];T1=[tuple(U[(j+l)%3]for l in range(3))for U in T];K=possible(T1,C)
  Q.append({**X,'missing_profiles':K})
  print(i,j,[(c['i'],c['ambient_paths'],c['paths_surviving_necessary_rowspaces'])for c in K],flush=True)
 Path('audit_D38_public_all_positive_nodes_result.json').write_text(json.dumps(Q,indent=2)+'\n')
if __name__=='__main__':run()
