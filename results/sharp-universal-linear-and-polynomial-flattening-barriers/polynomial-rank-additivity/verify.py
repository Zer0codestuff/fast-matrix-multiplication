#!/usr/bin/env python3
import itertools as it, json, random
from collections import Counter
C=Counter(); rng=random.Random(286)
def rank(a,p):
 a=[list(r) for r in a]; h=len(a); w=len(a[0]); j=0
 for k in range(w):
  t=next((i for i in range(j,h) if a[i][k]%p),None)
  if t is None:continue
  a[j],a[t]=a[t],a[j]; q=pow(a[j][k]%p,-1,p);a[j]=[(x*q)%p for x in a[j]]
  for i in range(j+1,h):
   q=a[i][k]%p
   if q:a[i]=[(x-q*y)%p for x,y in zip(a[i],a[j])]
  j+=1
  if j==h:break
 return j
def randinv(n,p):
 while True:
  a=[[rng.randrange(p) for _ in range(n)] for _ in range(n)]
  if rank(a,p)==n:return a
def outer(u,v,p):return [[x*y%p for y in v] for x in u]
def add(A,B,p):return [[(x+y)%p for x,y in zip(a,b)] for a,b in zip(A,B)]
def mul(A,c,p):return [[x*c%p for x in a] for a in A]
def zero(n):return [[0]*n for _ in range(n)]
def summ(xs,n,p):
 a=zero(n)
 for x in xs:a=add(a,x,p)
 return a
def kron(A,B,p):return [[x*y%p for x in a for y in b] for a in A for b in B]
def prod(xs,p):
 a=[[1]]
 for x in xs:a=kron(a,x,p)
 return a
def chk(c,k):
 assert c,k;C[k]+=1
for p,n,r,D in [(2,3,3,1),(2,3,3,2),(2,3,3,3),(3,4,4,2),(5,4,4,3),(7,3,3,2),(101,4,4,1),(101,4,4,2),(101,3,3,3)]:
 U=randinv(n,p);V=randinv(n,p); X=[outer([row[i] for row in U],V[i],p) for i in range(r)]; N=n**D
 # Actual coefficient expansion of (sum_i z_i X_i)^tensor D, all ordered words.
 P={}
 for word in it.product(range(r),repeat=D):
  key=tuple(sorted(word)); P[key]=add(P.get(key,zero(N)),prod([X[i] for i in word],p),p)
 terms={I:P[I] for I in it.combinations(range(r),D)};s=0
 for I,A in terms.items():
  explicit=summ((prod([X[i] for i in w],p) for w in it.permutations(I)),N,p)
  chk(A==explicit,'literal polarized coefficient'); q=rank(A,p)
  chk(q==len(list(it.permutations(I))),'actual distinct component rank');s=q
 keys=list(terms);m=len(keys); chk(rank(summ(terms.values(),N,p),p)==m*s,'full actual rank additivity')
 for sel in range(1<<m):
  S=[terms[I] for j,I in enumerate(keys) if sel>>j&1]
  chk(rank(summ(S,N,p),p)==len(S)*s,'all partial-sum rank additivity')
 for core in it.combinations(range(r),D-1):
  rem=[i for i in range(r) if i not in core];k0=len(rem)
  def L(A):return summ((prod(w,p) for w in it.permutations([X[i] for i in core]+[A])),N,p)
  for i in rem:chk(L(X[i])==terms[tuple(sorted(core+(i,)))],'literal linear-core image')
  chk(rank(L(summ((X[i] for i in rem),n,p)),p)==k0*s,'actual star sum rank')
  c=[rng.randrange(p) for i in rem]
  chk(L(summ((mul(X[i],v,p) for i,v in zip(rem,c)),n,p))==summ((mul(L(X[i]),v,p) for i,v in zip(rem,c)),N,p),'mixed linear-core map')
 # A nonadditive example: all component images coincide, no false additivity.
 chk(rank(summ([X[0],X[0]],n,p),p)<2,'nonadditive guard')
print(json.dumps({'checks':dict(sorted(C.items())),'total':sum(C.values()),'result':'PASS'},indent=2,sort_keys=True))
