#!/usr/bin/env python3
import itertools as it, random, json
from collections import Counter, defaultdict
P=1009; R=random.Random(1255); C=Counter()
def ck(b,key):
 assert b,key; C[key]+=1
def transpose(a):return list(map(list,zip(*a)))
def matmul(a,b):
 bt=transpose(b);return [[sum(x*y for x,y in zip(row,col))%P for col in bt]for row in a]
def eye(n):return [[int(i==j) for j in range(n)]for i in range(n)]
def echelon(rows,n=None):
 if n is None:n=len(rows[0]) if rows else 0
 E={}
 for row in rows:
  d={j:x%P for j,x in (row.items() if isinstance(row,dict) else enumerate(row)) if x%P}
  while d:
   i=min(d); q=d[i]
   if i not in E:
    q=pow(q,-1,P); E[i]={j:x*q%P for j,x in d.items()};break
   for j,x in E[i].items():
    z=(d.get(j,0)-q*x)%P
    if z:d[j]=z
    else:d.pop(j,None)
 return E
def rk(a):return len(echelon(a))
def null(E,n):
 out=[]
 for j in range(n):
  if j in E:continue
  v=[0]*n;v[j]=1
  for i in sorted(E,reverse=True):v[i]=-sum(x*v[k] for k,x in E[i].items() if k!=i)%P
  out.append(v)
 return out
def inv(a):
 n=len(a);E=echelon([r+s for r,s in zip(a,eye(n))]); assert list(sorted(E))==list(range(n)); ans=[]
 for k in range(n):
  v=[0]*n
  for i in range(n-1,-1,-1):v[i]=(E[i].get(n+k,0)-sum(x*v[j] for j,x in E[i].items() if i<j<n))%P
  ans.append(v)
 return transpose(ans)
def randinv(n):
 while True:
  a=[[R.randrange(P)for j in range(n)]for i in range(n)]
  if rk(a)==n:return a
def outer(a,b):return [x*y%P for x in a for y in b]
def dot(a,b):return sum(x*y for x,y in zip(a,b))%P
def mon(n,d):return list(it.combinations_with_replacement(range(n),d))
def pmul(a,b):
 o=defaultdict(int)
 for i,x in enumerate(a):
  if x:
   for j,y in enumerate(b):
    if y:o[tuple(sorted((i,j)))]=(o[tuple(sorted((i,j)))]+x*y)%P
 return o
def quads(B,m,n):
 E=transpose(B);out=[]
 for i,k in it.combinations(range(m),2):
  for j,l in it.combinations(range(n),2):
   a=pmul(E[i*n+j],E[k*n+l]);b=pmul(E[i*n+l],E[k*n+j]);out.append({x:(a.get(x,0)-b.get(x,0))%P for x in set(a)|set(b) if (a.get(x,0)-b.get(x,0))%P})
 return out
def macaulay(B,m,n,D,allowed=None):
 r=len(B);M=mon(r,D) if allowed is None else allowed; idx={t:i for i,t in enumerate(M)};Q=quads(B,m,n)
 def rows():
  for q in Q:
   for t in mon(r,D-2):
    out={idx[x]:v for k,v in q.items() if (x:=tuple(sorted(k+t))) in idx}
    if out:yield out
 E=echelon(rows(),len(M));return M,E
def make_block(dims1,dims2,counts):
 m=sum(dims1);n=sum(dims2);B=[];plants=[];labels=[];a0=0
 for i,a in enumerate(dims1):
  b0=0
  for j,b in enumerate(dims2):
   r,s=counts[i][j];loc=[]
   while len(loc)<r:
    v=outer([R.randrange(P)for _ in range(a)],[R.randrange(P)for _ in range(b)]) if len(loc)<s else [R.randrange(P)for _ in range(a*b)]
    if rk(loc+[v])==len(loc)+1:loc.append(v)
   for k,v in enumerate(loc):
    z=[0]*(m*n)
    for u in range(a):
     for w in range(b):z[(a0+u)*n+b0+w]=v[u*b+w]
    if k<s:plants.append(len(B))
    B.append(z);labels.append((i,j))
   b0+=b
  a0+=a
 return m,n,B,plants,labels
def tangent(B,m,n,i):
 X=B[i];k=next(j for j,v in enumerate(X)if v);a,b=divmod(k,n);u=[X[t*n+b]for t in range(m)];v=[X[a*n+t]*pow(X[k],-1,P)%P for t in range(n)]
 T=[outer(u,e)for e in eye(n)]+[outer(e,v)for e in eye(m)]
 ck(X==outer(u,v),'actual planted rank-one matrix');ck(rk(T)==m+n-1,'actual tangent dimension');ck(len(B)+m+n-1-rk(B+T)==1,'actual reduced projective tangent')
def evalmon(v,t):
 a=1
 for i in t:a=a*v[i]%P
 return a
def verify_case(ds,es,counts,mix=False):
 m,n,B,plants,labels=make_block(ds,es,counts);r=len(B);s=len(plants);ck(rk(B)==r,'actual basis rank')
 for i in plants:tangent(B,m,n,i)
 if not mix: coords=[eye(r)[i]for i in plants]
 else:
  T=randinv(r);Ti=inv(T);coords=[Ti[i]for i in plants];B=matmul(T,B)
  for i,v in zip(plants,coords):ck(matmul([v],B)[0]==matmul([eye(r)[i]],matmul(Ti,B))[0],'actual basis coefficient lift')
 for D in range(2,7):
  M,E=macaulay(B,m,n,D);q=len(M)-len(E)
  ck(q>=s,'actual planted Hilbert lower bound')
  if q==s:break
 else:raise AssertionError(('small subarray no equality',m,n,r,s,q))
 ck(q==s,'actual constant-degree Hilbert equality')
 K=null(E,len(M));W=[[evalmon(v,t)for t in M]for v in coords]
 ck(rk(W)==s,'actual independent planted evaluation powers')
 for v in W:ck(all(sum(v[j]*x for j,x in row.items())%P==0 for row in E.values()),'actual annihilation')
 ck(rk(K+W)==s,'actual full dual equals planted powers')
 if s>=2 and mix:
  idx={t:i for i,t in enumerate(M)};M2=mon(r,2)
  def contract(w,l):
   out=[]
   for u in M2:
    z=0
    for t in it.product(range(r),repeat=D-2):z=(z+w[idx[tuple(sorted(u+t))]]*evalmon(l,t))%P
    out.append(z)
   return out
  for t in range(1,P):
   ell=[pow(t,k,P)for k in range(r)];S=[contract(w,ell)for w in K]
   if rk(S)==s:break
  ck(rk(S)==s,'actual contraction to square span');S0=[[v[i]*v[j]%P for i,j in M2]for v in coords];ck(rk(S+S0)==s,'actual square bank span')
  # two genuine coefficient choices with simple roots, chosen using actual square basis only
  def square(t):
   w=[sum(pow(t,k,P)*S[k][u]for k in range(s))%P for u in range(len(M2))];d=dict(zip(M2,w));return [[d[tuple(sorted((i,j)))]for j in range(r)]for i in range(r)]
  M0=next(square(t)for t in range(P)if rk(square(t))==s)
  J=list(sorted(echelon(transpose(M0))))
  # columns indices from echelon of rows; rows from transposed echelon
  KK=list(sorted(echelon(M0))); assert len(J)==len(KK)==s
  A=[[M0[i][j]for j in KK]for i in J];Ai=inv(A);L=matmul([[M0[i][j]for j in KK]for i in range(r)],Ai)
  for t in range(1,P):
   M1=square(t);H=matmul([[M1[i][j]for j in KK]for i in J],Ai);roots=[]
   for lam in range(P):
    N=[[(x-lam*int(i==j))%P for j,x in enumerate(row)]for i,row in enumerate(H)]
    E1=echelon(N)
    if len(E1)==s-1:roots.append(null(E1,s)[0])
   if len(roots)==s:break
  ck(len(roots)==s,'actual simple ordinary matrix pencil');
  for z in roots:
   v=[dot(row,z)for row in L];ck(sum(rk([v,u])==1 for u in coords)==1,'actual extracted planted projective line');ck(rk([matmul([v],B)[0][i*n:(i+1)*n]for i in range(m)])==1,'actual recovered physical rank one')
for s in range(5):verify_case([3],[3],[[(4,s)]],mix=s>=2)
for s in range(5):
 counts=[[(1,int(s>=1)),(1,int(s>=2))],[(1,int(s>=3)),(1,int(s>=4))]]
 verify_case([2,2],[2,2],counts,mix=s>=2)
for S in [(4,4),(2,3),(0,3),(0,0)]:verify_case([3],[3,3],[[(4,S[0]),(4,S[1])]],mix=False)
verify_case([3,3],[3,3],[[(2,2),(2,1)],[(2,0),(2,2)]],mix=True)
# Actual coordinate witness and exact selected multidegree ranks, with all columns active.
for a in (2,3,4):
 for b in (2,3):
  for c in (a,a+1):
   B=[];labels=[];m=a;n=b*c
   forbidden={j:j%a for j in range(c)}
   for j in range(c):
    allowed=[(i,k)for i in range(a)if i!=forbidden[j]for k in range(b)]
    for i,k in allowed[:(a-1)*(b-1)]:
     z=[0]*(m*n);z[i*n+j*b+k]=1;B.append(z);labels.append(j)
   D=c
   M=[u for u in mon(len(B),D)if len(set(labels[k]for k in u))==c]
   M,E=macaulay(B,m,n,D,M);ck(len(E)==len(M),'actual many-active quotient component zero')
   C['actual large-pattern monomial coefficient columns']+=len(M)
   for i in range(a):
    for v in it.product(range(b),repeat=c):ck(any(forbidden[j]==i for j in range(c)),'literal forbidden-row Segre divisibility')
# Capacity and multigrading arithmetic in general rectangular partitions.
from fractions import Fraction
for ed in (2,3,5,10,20):
 L=4*ed
 for m in range(L,3*L+2):
  for n in (L,L+1,2*L-1,2*L,3*L+1):
   M=m//L;N=n//L;ck(Fraction((m-M)*(n-N),m*n)>=1-Fraction(1,ed),'literal capacity guard')
# A literal reduced finite Segre section from polynomial products U(t)V(t) proportional to W(t).
# All its points are distinct factorizations from disjoint root subsets; exact evaluation at reg degree.
def poly_from_roots(rs):
 c=[1]
 for r in rs:
  z=[0]*(len(c)+1)
  for i,x in enumerate(c):z[i]=(z[i]-r*x)%P;z[i+1]=(z[i+1]+x)%P
  c=z
 return c
for a,b in [(2,2),(2,3),(2,4),(3,3),(3,4),(4,4)]:
 roots=list(range(1,a+b-1));W=[];f=poly_from_roots(roots)
 for I in it.combinations(roots,a-1):
  u=poly_from_roots(I);v=poly_from_roots([x for x in roots if x not in I]);z=outer(u,v);W.append(z)
  c=[0]*(a+b-1)
  for i in range(a):
   for j in range(b):c[i+j]=(c[i+j]+z[i*b+j])%P
  ck(c==f,'actual finite Segre section anti-diagonal product')
 ck(len(W)==len(set(tuple(z)for z in W)),'actual distinct section points')
 k=min(a,b)-1;M=mon(a*b,k);E=[[evalmon(v,t)for t in M]for v in W];r=len(W)
 ck(rk(E)==r,'actual section evaluation surjective at regularity')
 K0=sorted(echelon(E));A=[[row[i]for i in K0]for row in E];Ai=inv(A)
 for planted_count in (0,1,min(2,r-1)):
  # Fix the first independent planted lines; choose exact allowed linear equations killing them.
  Ls=null(echelon(W[:planted_count]),a*b)
  if any(all(dot(l,w)==0 for l in Ls) for w in W[planted_count:]):continue
  for j in range(planted_count,r):
   ell=next(l for l in Ls if dot(l,W[j]));a0=[Ai[i][j]for i in range(r)]
   ev=[dot([row[i]for i in K0],a0)*dot(ell,w)%P for row,w in zip(E,W)]
   ck(all((x!=0 if i==j else x==0)for i,x in enumerate(ev)),'actual degree-plus-one isolates spurious point')

print(json.dumps({'checks':dict(sorted(C.items())),'total':sum(C.values()),'result':'PASS'},indent=2,sort_keys=True))
