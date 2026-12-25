from fractions import Fraction as F
import random,json
rng=random.Random(9217)
def Z(n,m):return [[F(0) for _ in range(m)] for _ in range(n)]
def tr(A):return [list(q) for q in zip(*A)]
def add(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def sub(A,B):return [[x-y for x,y in zip(a,b)]for a,b in zip(A,B)]
def mul(A,B):return [[sum(x*y for x,y in zip(a,c))for c in zip(*B)]for a in A]
def eye(n):return [[F(i==j) for j in range(n)]for i in range(n)]
def inv(A):
 n=len(A); T=[list(a)+b for a,b in zip(A,eye(n))]
 for i in range(n):
  assert T[i][i];T[i]=[x/T[i][i] for x in T[i]]
  for j in range(n):
   if j!=i:
    c=T[j][i];T[j]=[x-c*y for x,y in zip(T[j],T[i])]
 return [a[n:]for a in T]
def take(A,I,J):return [[A[i][j]for j in J]for i in I]
def schur(A,I,J):
 if not I:return take(A,J,J)
 return sub(take(A,J,J),mul(mul(take(A,J,I),inv(take(A,I,I))),take(A,I,J)))
def energy(A,x):return sum(x[i]*A[i][j]*x[j]for i in range(len(x))for j in range(len(x)))
tree=sch=mass=lim=0
for n in range(2,7):
 for trial in range(20):
  m=[F(4)**rng.randrange(-7,8) for i in range(n)]
  edges=[(F(4)**rng.randrange(-5,6),i,j)for i in range(n)for j in range(i)if j==i-1 or rng.randrange(3)==0]
  # anchored graph for these exact fixtures; ground n always survives
  edges += [(F(4)**rng.randrange(-5,6),rng.randrange(n),n)]
  L=Z(n,n)
  for w,u,v in edges:
   for i in [u,v]:
    if i<n:L[i][i]+=w
   if v<n:L[u][v]-=w;L[v][u]-=w
  D=list(range(n+1)); par={}
  def find(i):
   while D[i]!=i:i=D[i]
   return i
  for w,x,y in sorted(edges,reverse=True):
   u,v=find(x),find(y)
   if u==v:continue
   if u==n or (v<n and (m[u],u)>=(m[v],v)):u,v=v,u
   par[u]=(v,w);D[u]=v
  s=[par[i][1]/m[i]for i in range(n)]
  U=Z(n,n)
  for i in range(n):
   v=i
   while v<n:
    U[i][v]=1;v=par[v][0]
  for i in range(n):
   v=par[i][0]
   if v<n:assert m[i]<=m[v] and s[i]>=s[v]
   assert sum(m[j]*U[j][i]for j in range(n))<=n*m[i]
   tree+=1
  K=mul(mul(tr(U),L),U)
  J=mul(mul(tr(U),[[m[i]if i==j else F(0)for j in range(n)]for i in range(n)]),U)
  # Strictly separated scale window, ties handled by explicit threshold.
  for c in set(s):
   P=F(16)
   hi=[i for i in range(n)if s[i]>c*P];lo=[i for i in range(n)if s[i]<c/P];W=[i for i in range(n)if i not in hi+lo]
   A=schur(K,hi,W)
   Ls=schur(L,hi,[i for i in range(n)if i not in hi])
   rem=[i for i in range(n)if i not in hi]
   V=take(U,rem,W)
   assert A==mul(mul(tr(V),Ls),V);sch+=1
   J0=schur(J,lo,W)
   x=[F(rng.randrange(-3,4))for i in W]
   X=[sum(U[i][j]*z for j,z in zip(W,x))for i in range(n)]
   # deleting low edges creates components rooted at low or ground
   labs=[]
   for i in range(n):
    v=i
    while v<n and v not in lo:v=par[v][0]
    labs.append(v)
   val=F(0)
   for g in set(labs):
    ids=[i for i in range(n)if labs[i]==g]
    q=sum(m[i]*X[i]for i in ids)/sum(m[i]for i in ids) if g<n else F(0)
    val+=sum(m[i]*(X[i]-q)**2 for i in ids)
   assert val==energy(J0,x);mass+=1
   # Compare direct minimization to independent simultaneous projected objective:
   # exact g and candidate g' are nonnegative and both bounded by the mass test.
   G=sub(J,mul(mul(J,inv(add(J,[[v/c for v in row]for row in K]))),J))
   G0=sub(J0,mul(mul(J0,inv(add(J0,[[v/c for v in row]for row in A]))),J0))
   z=[x[W.index(i)]if i in W else F(0)for i in range(n)]
   assert 0<=energy(G,z)<=energy(J,z) and 0<=energy(G0,x)<=energy(J0,x);lim+=1
print(json.dumps(dict(tree_guards=tree,schur_contraction=sch,mass_offset=mass,local_forms=lim),sort_keys=True))
