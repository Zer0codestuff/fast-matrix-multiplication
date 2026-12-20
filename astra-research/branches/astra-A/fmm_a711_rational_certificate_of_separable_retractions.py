"""Independently verify binary retractions physically and attempt exact rational lifts."""
import json,itertools,glob,collections,sys
from fractions import Fraction
from flint import fmpz_mat,fmpq_mat
A=json.load(open('FMM-A506-odd-denominator-four-core-alignment.json'));O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));Q=json.load(open(A['source']))
P=[[[int(Fraction(x))for x in q]for q in row]for row in A['global_lift']]
D=[49,63,63]
def loc(b):
 U=P[0][6*b:6*b+6]; W=P[2][6*b:6*b+6]
 V=P[1][9*b:9*b+9]if b<3 else [[sum(P[1][9*i+j][k]for i in range(3))for k in range(63)]for j in range(9)]
 return W,V,U
def vecsum(L,n):return [sum(z) for z in zip(*L)]if L else [0]*n
def apply(X,v):return vecsum([[x*a for a in b]for x,b in zip(v,X)if x],len(X[0]))
def binary_projection_from_columns(M,bases,dim):
 # Invert the actual native and complement coordinate matrix over F2 without using SAT row ops.
 n=len(bases);keys=sorted(map(int,M));A=[[(u%2)for u in v]for v in bases]+[[int(j==i)for j in range(dim)]for i in keys]
 assert len(A)==dim
 R=[[int(i==j)for j in range(n)]for i in range(n)]+[[int(u)for u in M[str(i)]]for i in keys]
 L=[x+y for x,y in zip(A,R)]
 for j in range(dim):
  p0=next(i for i in range(j,dim)if L[i][j]);L[j],L[p0]=L[p0],L[j]
  for i in range(dim):
   if i!=j and L[i][j]:L[i]=[x^y for x,y in zip(L[i],L[j])]
 return [v[dim:]for v in L]
def rational_projection(K,N):
 # Greedily find an exact independent basis of the killed columns (row low pivot order).
 def gauss(V,P,f):
  V=list(map(Fraction,V))
  for j,U in sorted(P.items()):
   if V[j]:
    c=V[j]
    V=[x-c*y for x,y in zip(V,U)]
  j=next((i for i,x in enumerate(V)if x),None)
  if j is None:return False
  P[j]=[x/V[j]for x in V];f.append(V);return True
 d=len(N[0]);P0={};A0=[]
 for u in K:gauss(u,P0,A0)
 r=len(A0);P1=P0.copy();A1=[];S=[]
 for u in N:S.append(gauss(u,P1,A1))
 if not all(S):return r,len(A1),None
 # Build square invertible matrix with the actual K-row basis, actual native rows,
 # then literal coordinate rows. RREF fractions are only used to select independent rows.
 Rows=[];PP={};Tmp=[]
 for u in K:
  if gauss(u,PP,Tmp):Rows.append(u)
 assert len(Rows)==r
 for u in N:
  assert gauss(u,PP,Tmp);Rows.append(u)
 for i in range(d):
  u=[int(i==j)for j in range(d)]
  if gauss(u,PP,Tmp):Rows.append(u)
 assert len(Rows)==d
 n=len(N);R=[[int(i==r+j)for j in range(n)]for i in range(d)]
 P=fmpq_mat(Rows).solve(fmpq_mat(R));L=[[P[i,j]for j in range(n)]for i in range(d)]
 assert all(not any(apply(L,k))for k in K)
 assert [apply(L,u)for u in N]==[[int(i==j)for j in range(n)]for i in range(n)]
 return r,len(A1),L
out=[]
for file in sorted(glob.glob('FMM-A710-global-separable-retraction-block*-axis*-slack0-seed2.json')):
 F=json.load(open(file));B=F['block'];a=F['axis'];W=F['witness'];N=loc(B);R=[]
 if W is None:
  print(B,a,F['status'],flush=True);continue
 H=set(Q['cores'][B]['slots']);keep=set(range(313))-H
 for K,u,M in zip([i for i in range(3)if i!=a],W['kill_indices'],W['retractions']):
  V=O['uvw'[K]];P0=binary_projection_from_columns(M,N[K],D[K])
  assert [tuple(x%2 for x in apply(P0,y))for y in N[K]]==[tuple(int(i==j)for j in range(len(N[K])))for i in range(len(N[K]))]
  kill={i for i in keep if not any(z%2 for z in apply(P0,V[i]))};assert kill==set(u)
  r,s,L0=rational_projection([V[i]for i in u],N[K])
  R.append(dict(axis=K,native_dimension=len(N[K]),killed=len(u),rational_killed_rank=r,rational_native_gain=s,
    binary_matrix=P0,rational_matrix=[[str(x)for x in l]for l in L0]if L0 else None))
 assert set.union(*map(set,W['kill_indices']))==keep
 print(B,a,'binary independently verified; rational gain',[(v['rational_killed_rank'],v['rational_native_gain'],v['native_dimension'])for v in R],flush=True)
 out.append(dict(block=B,axis=a,cover=len(keep),axes=R,rational_cover=all(z['rational_matrix']for z in R)))
with open(f'FMM-A711-rational-certificate-of-separable-retractions{sys.argv[1] if len(sys.argv)>1 else ""}.json','x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
