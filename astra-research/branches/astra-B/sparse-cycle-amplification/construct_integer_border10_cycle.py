"""Reconstruct the native 10-slot Laurent lift; all coefficients verified."""
from collections import defaultdict, Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json, hashlib
import sympy as s
from scout_bini_laurent_cycle_lift import HERE,SOURCE,load,coefs

def clean(X):
 return {i:tuple(v)for i,v in X.items()if any(v)}
def add(X,Y,f=Q(1)):
 R={}
 for k in set(X)|set(Y):
  if k not in X:R[k]=tuple(f*u for u in Y[k])
  elif k not in Y:R[k]=X[k]
  else:R[k]=tuple(u+f*v for u,v in zip(X[k],Y[k],strict=True))
 return clean(R)
def shift(X,t):
 return {k+t:v for k,v in X.items()}
def scale(X,c):
 return {k:tuple(c*t for t in V)for k,V in X.items()}
def run():
 L=[[1,0],[0,1],[1,1]]
 T=load((2,1,0))
 T=[([R[0][2*i+q]for i in (1,0,2)for q in range(2)],R[1],[R[2][2*i+q]for i in (1,0,2)for q in range(2)])for R in T]
 for k,(A,B,O) in enumerate(T):
  New=[]
  for i,q in product(range(3),range(2)):
   j=(i+q)%3; H=defaultdict(int)
   for a in range(2):
    for e,v in O[2*i+a].items():H[e]+=L[j][a]*v
   New.append({e:v for e,v in H.items()if v})
  T[k]=(A,B,New)
 D=[]
 for S in T:
  X=defaultdict(lambda:[Q(0)]*36)
  for i,j in product(range(6),repeat=2):
   for (e,v),(f,w) in product(S[0][i].items(),S[2][j].items()):X[e+f][6*i+j]+=v*w
  D.append(clean(X))
 F=[];N=[]
 for i,X in enumerate(D):
  C={0:tuple(Q(j==i)for j in range(10))}
  for t in range(100):
   if not X:raise AssertionError
   e=min(X);X=shift(X,-e);C=shift(C,-e)
   for k,U,V in F:
    w=X[0][k]
    if not w:continue
    X=add(X,U,-w);C=add(C,V,-w)
    if 0 not in X:break
   if 0 in X:
    k=next(j for j in range(36)if X[0][j]);a=1/X[0][k]
    F.append((k,scale(X,a),scale(C,a)));N.append(t);break
  else:raise AssertionError
 P=s.Matrix.hstack(*(s.Matrix(X[0])for k,X,C in F));assert P.rank()==10
 B=[defaultdict(Q)for _ in range(60)]
 for j,q in product(range(3),range(2)):
  Y=[0]*36
  for i in range(3):
   if j in (i,(i+1)%3):Y[(2*i+q)*6+2*i+int(j!=i)]=1
  sol=P.gauss_jordan_solve(s.Matrix(Y))[0]
  assert P*sol==s.Matrix(Y)
  for a,(_,X,C)in zip(sol,F,strict=True):
   if not a:continue
   for e,V in C.items():
    for k,v in enumerate(V):
     if v:B[6*k+2*j+q][e]+=Q(a)*v
 N0=[(A,[{e:v for e,v in B[6*i+j].items()if v}for j in range(6)],C)for i,(A,_,C)in enumerate(T)]
 P0=coefs(N0)
 assert min(P0)==0
 V0={(2*i+q,2*j+q,2*i+int(j!=i)):1 for i in range(3)for j in (i,(i+1)%3)for q in range(2)}
 assert P0[0]==V0
 assert all(Q(v).denominator==1 for S in N0 for M in S for R in M for v in R.values())
 arch=dict(ring='Z[t,t^-1]',rank_upper=10,num_Coefficients=6**3,outputs=[(i,j)for i in range(3)for j in (i,(i+1)%3)],terms=[[[[e,int(v)]for e,v in sorted(V.items())]for V in Q0]for S in N0 for Q0 in ()],source_sha256=hashlib.sha256(SOURCE.read_bytes()).hexdigest(),source='Moosbauer codegen mirrored Bini 2×2×3 chart at arbenson/fast-matmul 132358be7a6a',output_column_lift=L,orientation=[2,1,0],row_permutation=[1,0,2],nonzero_error_degrees={str(k):len(v)for k,v in P0.items()if k})
 arch['terms']=[[[[[e,int(v)]for e,v in sorted(V.items())]for V in Q0]for Q0 in S]for S in N0]
 (HERE/'C6-WIDTH2-INTEGER-LAURENT10.json').write_text(json.dumps(arch,indent=2)+'\n')
 print('exact',len(N0),min(P0),max(P0),arch['nonzero_error_degrees'], 'negative slots',min(e for S in N0 for R in S for V in R for e in V),flush=True)
if __name__=='__main__':run()
