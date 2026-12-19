#!/usr/bin/env python3
"""Try mapping the final seven-term exception onto ordinary 2x2 multiplication."""
from finish import *
def ker(M,n):
 A=[list(map(Fraction,row)) for row in M];p=[];i=0
 for j in range(n):
  k=next((k for k in range(i,len(A))if A[k][j]),None)
  if k is None:continue
  A[i],A[k]=A[k],A[i];v=A[i][j];A[i]=[x/v for x in A[i]]
  for k in range(len(A)):
   if k==i or not A[k][j]:continue
   v=A[k][j];A[k]=[x-v*y for x,y in zip(A[k],A[i])]
  p.append(j);i+=1
 return [[(1 if j==l else -A[p.index(j)][l] if j in p else 0)for j in range(n)]for l in range(n)if l not in p]
def maps(cir,bs,h):
 M=[[rel[i]*bs[h[i]][j] for i in range(7)]for rel in cir for j in range(4)]
 v=ker(M,7);return v[0] if len(v)==1 and all(v[0]) else None
def main():
 d=json.loads(src.read_bytes());I=(49,116,195,255,263,264,269);F=[[d[k][i]for i in I]for k in "uvw"]
 # Rows for Strassen products M1 through M7. The output is stored as
 # coefficient order C11,C12,C21,C22 here; transposition is immaterial.
 Std=[
 [[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]],
 [[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]],
 [[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]]]
 for a,b,c in itertools.product(range(4),repeat=3):
  v=sum(x[a]*y[b]*z[c]for x,y,z in zip(*Std))
  assert v==int(a%2==b//2 and c==2*(a//2)+b%2)
 deps=[ker(zip(*X),7)for X in F]
 # Fix the common central label; enumerate the other six consistently.
 for p in itertools.permutations(range(1,7)):
  h=list(p);h.insert(4,0)
  alpha=maps(deps[0],Std[0],h)
  if not alpha:continue
  gamma=maps(deps[2],Std[2],h)
  if not gamma:continue
  beta=[1/Fraction(x*y)for x,y in zip(alpha,gamma)]
  if any(sum(r[i]*beta[i]*Std[1][h[i]][j]for i in range(7))for r in deps[1]for j in range(4)):continue
  Q=[alpha,beta,gamma]
  for rel,X,co in zip(deps,Std,Q):
   assert all(sum(r[i]*co[i]*X[h[i]][j]for i in range(7))==0 for r in rel for j in range(4))
  assert all(alpha[i]*beta[i]*gamma[i]==1 for i in range(7))
  print(json.dumps({"support":I,"match":h,"scales":[[str(s)for s in v]for v in Q],"target":"2x2 times 2x2 multiplication","target_equations":64},indent=2));return
 print("no native slotwise Strassen projection")
if __name__=="__main__":main()
