#!/usr/bin/env python3
"""Exact finite-field recovery from observed rectangular matrix slices."""
import itertools,json,random,subprocess
from pathlib import Path
C=itertools.combinations
D=Path(__file__).resolve().parent
def tr(A):return [list(r)for r in zip(*A)]
def mod_elim(A,p,d=None):
 if not A:return [],[]
 A=[[(x%p)for x in r]for r in A];n=len(A[0])if d is None else d;j=0;inds=[]
 for i in range(n):
  t=next((k for k in range(j,len(A))if A[k][i]),None)
  if t is None:continue
  A[t],A[j]=A[j],A[t];q=pow(A[j][i],-1,p);A[j]=[x*q%p for x in A[j]]
  for k in range(len(A)):
   if k==j:continue
   v=A[k][i]
   if v:A[k]=[(x-v*y)%p for x,y in zip(A[k],A[j])]
  inds.append(i);j+=1
 return A[:j],inds
def rank(A,p):return len(mod_elim(A,p)[1])
def kernel(A,p):
 R,J=mod_elim(A,p);n=len(A[0])
 return [[int(j==t)if j not in J else -R[J.index(j)][t]%p for j in range(n)]for t in range(n)if t not in J]
def canon(a,p):
 h=next(v for v in a if v%p);return tuple(v*pow(h,-1,p)%p for v in a)
def seedmat(p,m,n,r,seed):
 l=r-m;assert p>l+2 and r>=5*l+2 and r<2*n
 rng=random.Random(seed)
 # Each group is five rational points on a separately seeded conic.
 a=[]
 for i in range(l):
  while True:
   M=[[rng.randrange(p)for _ in range(3)]for _ in range(3)]
   if rank(M,p)==3:break
  a.extend(canon([sum(x*y for x,y in zip(row,[1,t,t*t]))%p for row in M],p)for t in range(5))
 while len(a)<r:
  v=[rng.randrange(p)for i in range(3)]
  if any(v):a.append(canon(v,p))
 if len(set(a))!=r:return
 drop=set(range(0,5*l,5));rest=[j for j in range(r)if j not in drop]
 b=[[int(j==i)for j in rest]for i in range(r)]
 for s,i in enumerate(range(0,5*l,5)):
  b[i]=[(-sum(b[j][h]for j in range(i+1,i+5))-b[5*l][h]-(s+1)*b[5*l+1][h])%p for h in range(m)]
 c=[[0]*n for _ in range(r)]
 v=list(range(r));rng.shuffle(v);col=0
 for i in range(0,r//3*3,3):
  I=v[i:i+3]
  if rank([a[j]for j in I],p)!=3:return
  c[I[0]][col]=c[I[1]][col+1]=c[I[2]][col]=c[I[2]][col+1]=1;col+=2
 for j in v[r//3*3:]:
  c[j][col]=1;col+=1
 assert col<=n
 t=[[[sum(x[h]*y[i]*z[j]for x,y,z in zip(a,b,c))%p for j in range(n)]for i in range(m)]for h in range(3)]
 return t,a,b,c
def flatten(T,m,n,p):
 A,B,C=T
 Z=[[0]*n for _ in range(m)];ng=lambda U:[[-x%p for x in v]for v in U]
 return [a+b+c for X,Y,W in [(Z,ng(C),B),(C,Z,ng(A)),(ng(B),A,Z)]for a,b,c in zip(X,Y,W)]
def find(T,m,n,p,r):
 F=flatten(T,m,n,p);ker=kernel(tr(F),p)
 assert len(ker)==3*m-2*r
 S=f"{p} {m} {len(ker)}\n"+"\n".join(" ".join(map(str,v))for v in ker)
 z=subprocess.run([str(D/"projective.run")],input=S,text=True,capture_output=True,check=True)
 out={}
 for s in z.stdout.splitlines():
  a,*b=tuple(map(int,s.split()))[:3],tuple(map(int,s.split()))[3:]
  out.setdefault(a,[]).extend(b)
 return out,z.stderr.strip()
def solve(T,ab,m,n,p):
 a=list(ab);b=[ab[u][0]for u in a];r=len(a)
 A=tr([[t*w%p for t in u for w in v]for u,v in zip(a,b)])
 Y=[v for M in T for v in M];Z,I=mod_elim([u+v for u,v in zip(A,Y)],p,r)
 assert I==list(range(r)) and len(Z)==r
 c=[v[r:]for v in Z]
 assert all(len(v)==n for v in c)
 for i,j,h in itertools.product(range(m),range(n),range(3)):
  assert sum(a[k][h]*b[k][i]*c[k][j]for k in range(r))%p==T[h][i][j]
 return a,b,c
def main():
 res=[]
 for p,m,n,r in [(17,13,10,15),(31,16,12,18),(43,18,14,21),(61,22,18,27),(67,25,20,30)]:
  for seed in range(3753,4000):
   S=seedmat(p,m,n,r,seed)
   if S is None:continue
   T,aa,bb,cc=S;f,log=find(T,m,n,p,r)
   if len(f)!=r or not all(len(v)==1 for v in f.values()):continue
   got=solve(T,f,m,n,p)
   assert set(zip(got[0],(canon(v,p)for v in got[1])))==set(zip(aa,(canon(v,p)for v in bb)))
   break
  else:raise RuntimeError("no exact fixture")
  res.append({"p":p,"m":m,"n":n,"r":r,"seed":seed,"coefficient_checks":3*m*n,"observed_projective_search":log})
 print(json.dumps(res,indent=2))
if __name__=="__main__":main()
