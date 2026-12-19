"""Exact synthetic counterexample to separate-lattice direction sufficiency for multilevel flags."""
from pathlib import Path
from itertools import product, permutations
from sympy import Matrix,eye,zeros
from math import gcd,lcm
from audit_D38_multilevel_outer_flags import flags,canonical
import json

def prim(X):
 d=lcm(*(int(x.q)for x in X));P=tuple(int(x*d)for x in X);g=gcd(*P)
 return tuple(v//g for v in P)if g else P

def ray(X):
 Q=prim([Matrix([v])[0]for v in X])
 return tuple((1 if next((v for v in Q if v),1)>0 else -1)*x for x in Q)
def null(V,d):
 M=Matrix(V)if V else zeros(0,d);return [tuple(x)for x in M.nullspace()]
def closure(V,d,meet):
 U=[];Y=set()
 def add(X):
  Q=canonical(X,d)
  if Q and Q not in Y:U.append(Q);Y.add(Q)
 for x in V:add(x)
 for h,A in enumerate(U):
  for B in U[:h]:
   add(null(null(A,d)+null(B,d),d)if meet else A+B)
 return U
def menu(T):
 # Mirror pinned Java raw columns, standard dirs, separate lattice bases and positive-node generics.
 d=3;A=[list(zip(*z[0].tolist()))for z in T];S=[list(map(tuple,z[2].tolist()))for z in T]
 G=set()
 def add(V):
  t=ray(V)
  if any(t):G.add(t)
 for V in A+S:
  for v in V:add(v)
 for v in eye(3).tolist():add(v)
 maxCoef=max(1,max(abs(x)for v in A+S for y in v for x in y))
 for genericBound in range(1,10): # independent proof below for all positive parameters
  t=maxCoef+1+max(0,genericBound-1)
  for X in closure([null(a,d)for a in A],d,True)+closure(S,d,False):
   U=[prim([Matrix([v])[0]for v in y])for y in X]
   for y in U:add(y)
   for h in range(t,t+len(U)+1):
    add([sum(h**k*U[k][j]for k in range(len(U)))for j in range(d)])
  for h in range(t,t+2*d+2):
   W=[h**i for i in range(d)];add(W);add(W[::-1])
 return G,A,S
def run():
 d=3;target=(1,-1,-1);K=(15,10)
 # Four gadgets: first/outgoing prefix forces X1 and X2, incoming forces S1 and S2 tail space.
 T=[(Matrix([[0,0,0],[1,0,0],[0,1,0]]),eye(3),eye(3)),
    (Matrix([[0,0,0],[1,0,0],[-1,0,0]]),eye(3),eye(3)),
    (eye(3),eye(3),Matrix([[1,-1,0],[0,0,1],[0,0,0]])),
    (eye(3),eye(3),Matrix([[0,0,1],[0,0,0],[0,0,0]]))]
 # Exact matrix multiplication outer seed by adjoining canceling pair per gadget.
 M=[]
 for i,j,k in product(range(3),repeat=3):
  b=[zeros(3)for x in range(3)];b[0][i,j]=b[1][j,k]=b[2][k,i]=1;M.append(tuple(b))
 T0=T+[(a,-b,c)for a,b,c in T]+M
 for X,K0 in [(T,K),(T0,(255,170))]:
  G,A,S=menu(X)
  # Exact nondegenerate witnesses from subspace rank; inspect one which dominates target.
  R,Z=flags(X,0,(1,2))
  M0=[(m,H)for m,H in R if all(v|w==w for v,w in zip(K0,m,strict=True))];assert M0
  H=Matrix(M0[0][1]);lad=H.inv();assert ray(lad[1,:])==target and target not in G
  # Prove arbitrary-positive-node absence: only arrangement subspaces containing target
  # can produce that ray; its basis coordinates have mixed signs in all of them.
  AR=closure([null(a,d)for a in A],d,True)+closure(S,d,False);N=[]
  for Z in AR:
   P=Matrix(Z).T;Q=Matrix(target)
   if P.row_join(Q).rank()>P.cols:continue
   v=P.gauss_jordan_solve(Q)[0]
   assert any(x<0 for x in v) and any(x>0 for x in v)
   N.append(([[str(v)for v in y]for y in Z],list(map(str,v))))
  print(len(X),len(G),len(R),lad,M0[0][0],N,flush=True)
  W=dict(products=len(X),candidate_rays_generic_bound_1_to_9=len(G),missing_row_ray=target,target_masks=K0,actual_masks=M0[0][0],exact_rows=[[str(v)for v in y]for y in lad.tolist()],lattice_spaces_containing_missing_ray=N)
  if len(X)==4:out=[W]
  else:out.append(W)
 Path('audit_D38_multilevel_mixedcell_counterexample_result.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run()
