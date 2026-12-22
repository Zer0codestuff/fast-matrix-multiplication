#!/usr/bin/env python3
"""Independent branched replay. No imports from the constructor."""
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
import gzip,sys,json,hashlib,random,math

def go(path,h0,h1):
 hsh=hashlib.sha256()
 with gzip.open(path,'rt')as f:
  tag,n,k,l,R=f.readline().split();n,k,l,R=map(int,(n,k,l,R))
  assert tag=='FMMQ1' and n==k==l and n%4==0
  h=h0+h1;d=2*h+2;m=d-2
  assert n==4*h
  w=[1]*(h0+1)+[-1]*h0+[-1]*(h1+1)+[1]*h1
  assert sum(w)==0
  def matrices(shift):
   E=[[0]*m for _ in range(d)];P=[[0]*d for _ in range(m)]
   b0=f0=0
   for hh,sg in ((h0,1),(h1,-1)):
    N=[b0+hh+1+((r+shift)%hh)for r in range(hh)]
    for r in range(hh-1):
     c=f0+r
     E[N[r]][c]=1;E[N[r+1]][c]=-1
     for k in range(r+1,hh):P[c][N[k]]=P[c][b0+k]=sg
    for i in range(hh+1):
     k=f0+hh-1+i;j=N[i%hh]
     E[b0+i][k]=E[j][k]=1
     for u in range(b0,b0+2*hh+1):P[k][u]=-sg*int(u!=b0+i)
    b0+=2*hh+1;f0+=2*hh
   assert all(sum(x*y for x,y in zip(w,a))==0 for a in list(zip(*E))+P)
   for i,j in product(range(m),repeat=2):
    assert sum(P[i][t]*w[t]*E[t][j]for t in range(d))==(i==j)
   def onbank(i,j):return (i<2*h0+1)==(j<2*h0+1)
   for i,j in product(range(d),repeat=2):
    if onbank(i,j):
     sg=1 if i<2*h0+1 else -1
     ref=w[j]*(i==j)-sg
    else:ref=0
    assert sum(E[i][k]*P[k][j] for k in range(m))==ref
   return [[(u,v)for u,v in enumerate(row)if v]for row in E],[[ (u,P[u][j]) for u in range(m)if P[u][j]]for j in range(d)]
  Es,Ps=zip(*(matrices(s)for s in (0,1,2)))
  @lru_cache(maxsize=None)
  def L(a,b,c,i,j):
   return tuple(((b*m+u)*n+(c*m+v),p*q)for u,p in Es[a][i]for v,q in Ps[(a+1)%3][j])
  def linear(T):
   x=Counter()
   for s,l in T:
    for k,a in l:x[k]+=s*a
   return tuple(sorted((i,z)for i,z in x.items()if z))
  bcount=Counter(); terms=0; raw_coeff=0
  g=random.Random(137+R)
  M=[[[tuple(g.randrange(-2,3)for _ in range(4))for _ in range(n*n)]for a in range(2)] for _ in range(2)]
  Y=[[[0,0,0,0]for _ in range(n*n)]for _ in M]
  def matmul(X,Y):
   a,b,c,d=X;e,f,g,h=Y
   return(a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
  def emit(s,FX,FY,FZ,slot):
   nonlocal terms,raw_coeff
   Q=[FX,FY,FZ]
   # Build as elementary signed layers from coefficient multiplicity.
   def layers(q):
    m=max((abs(v)for _,v in q),default=0);assert m<=2
    return [tuple((i,v//abs(v))for i,v in q if abs(v)>k)for k in range(m)]
   La=list(map(layers,Q))
   for xs in product(*La):
    q=next(f)
    hsh.update(q.encode())
    st,den,*r=map(int,q.split());assert st==s and den==1 and abs(st)==1
    at=0;parsed=[]
    for a in range(3):
     c=r[at];at+=1
     ee=tuple(zip(r[at:at+2*c:2],r[at+1:at+2*c:2]))
     assert 0<c and ee==xs[a] and all(0<=idx<n*n and abs(v)==1 for idx,v in ee)
     at+=2*c;parsed.append(ee);raw_coeff+=c
    assert at==len(r)
    for X,Z in zip(M,Y):
     A=[]
     for way in range(2):
      W=[0,0,0,0]
      for i,mu in parsed[way]:
       for j,v in enumerate(X[way][i]):W[j]+=mu*v
      A.append(W)
     P=matmul(*A)
     for i,mu in parsed[2]:
      j=(i%n)*n+i//n
      for b,p in enumerate(P):Z[j][b]+=st*mu*p
    bcount[slot]+=1;terms+=1
  for f0 in range(2):
   for j0,j1,j2 in combinations(range(d),3):
    for cycle in ((j0,j1,j2),(j0,j2,j1)):
     ed=list(zip(cycle,cycle[1:]+cycle[:1]))
     emit(math.prod(w[t]for t in cycle),*(linear((1,L(a,f0,f0,i,j))for i,j in ed)for a in range(3)),slot='distinct')
   for i,j in combinations(range(d),2):
    P=[linear(((1,L(a,f0,f0,i,j)),(1,L(a,f0,f0,j,i))))for a in range(3)]
    H=[linear(((w[j],L(a,f0,f0,i,i)),(w[i],L(a,f0,f0,j,j))))for a in range(3)]
    assert max(map(abs,(v for l in H for _,v in l)))==1
    if w[i]==w[j]:
     for _ in range(2):emit(w[i],*P,slot='same-sign-cube')
    for b in range(3):emit(1,*(H[a]if a==b else P[a]for a in range(3)),slot='repeat-residual')
   for i in range(d):
    for _ in range(2):
     emit(w[i],*(L(a,f0,f0,i,i)for a in range(3)),slot='pure')
  # Different construction of the mixed slot: cyclically rotate macro indices;
  # mode 1 additionally flips both fine bits in the signed leading corner.
  cc=[((0,0,0,1,-1),(1,0,1,2,1),(0,1,2,0,1)),
      ((0,1,1,2,1),(0,0,2,0,1),(1,0,0,1,1)),
      ((1,0,2,0,-1),(0,1,0,1,1),(0,0,1,2,1))]
  for bit in range(2):
   for t in product(range(d),repeat=3):
    V=[linear((s,L(a,b^bit,c^bit,t[i],t[j]))for b,c,i,j,s in cc[a])for a in range(3)]
    emit(math.prod(w[i]for i in t),*V,slot='mixed')
  assert terms==R and f.read()==''
  for X,Z in zip(M,Y):
   for i,j in product(range(n),repeat=2):
    true=[0,0,0,0]
    for k in range(n):
     for b,v in enumerate(matmul(X[0][i*n+k],X[1][k*n+j])):true[b]+=v
    assert true==Z[i*n+j]
  print(json.dumps(dict(n=n,count=terms,body_sha=hsh.hexdigest(),nonzero_word_coefficients=raw_coeff,
    slots=bcount,independent_tree_inverse_checks=3*m*m,independent_E_P_projectors=3*d*d,
    noncommuting_outputs=len(M)*n*n,all_exact=True),sort_keys=True))
if __name__=='__main__':go(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
