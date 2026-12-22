#!/usr/bin/env python3
"""Independent branched replay. No imports from the constructor."""
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
import gzip,sys,json,hashlib,random,math

def go(path):
 hsh=hashlib.sha256()
 with gzip.open(path,'rt')as f:
  tag,n,k,l,R=f.readline().split();n,k,l,R=map(int,(n,k,l,R))
  assert tag=='FMMQ1' and n==k==l and n%4==0
  h=n//4;d=2*h+1;m=d-1
  pos=range(h+1);neg=range(h+1,d)
  w=[1]*(h+1)+[-1]*h
  def matrices(shift):
   N=[h+1+((r+shift)%h)for r in range(h)]
   E=[[0]*m for _ in range(d)];P=[[0]*d for _ in range(m)]
   for r in range(h-1):
    E[N[r]][r]=1;E[N[r+1]][r]=-1
    # Cut after this link. Initial chain has one extra + leaf.
    # The zero-weight side follows the cut, with boundary N[r+1].
    for k in range(r+1,h):
     P[r][N[k]]=P[r][k]=1
   for i in pos:
    k=h-1+i;j=N[i%h]
    E[i][k]=E[j][k]=1
    P[k]=[-int(u!=i)for u in range(d)]
   assert all(sum(x*y for x,y in zip(w,a))==0 for a in list(zip(*E))+P)
   for i,j in product(range(m),repeat=2):
    assert sum(P[i][t]*w[t]*E[t][j]for t in range(d))==(i==j)
   # Check both directions of the original anchored chart rebase.
   v=h;J=[u for u in range(d)if u!=v]
   E0=[[int(t==j) if t!=v else -w[j] for j in J]for t in range(d)]
   P0=[[w[j]*int(t==j)-1 for t in range(d)]for j in J]
   def mul(A,B):return [[sum(x*y for x,y in zip(a,b))for b in zip(*B)]for a in A]
   def wt(H):return [[w[t]*v for v in x]for t,x in enumerate(H)]
   S=mul(P0,wt(E));T=mul(P,wt(E0))
   Id=[[int(i==j)for j in range(m)]for i in range(m)]
   assert mul(E0,S)==E and mul(T,P0)==P
   assert mul(S,T)==mul(T,S)==Id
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
  B=[[[ ]for _ in range(3)] for _ in range(2)]
  u=[(1,0,0,1),(0,0,1,1),(1,0,0,0),(0,0,0,1),(1,1,0,0),(-1,0,1,0),(0,1,0,-1)]
  v=[(1,0,0,1),(1,0,0,0),(0,1,0,-1),(-1,0,1,0),(0,0,0,1),(1,1,0,0),(0,0,1,1)]
  z=[(1,0,0,1),(0,1,0,-1),(0,0,1,1),(1,1,0,0),(-1,0,1,0),(0,0,0,1),(1,0,0,0)]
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
   for i in neg:emit(-1,*(L(a,f0,f0,i,i)for a in range(3)),slot='negative-pure')
  # Different construction of the mixed slot: cyclically rotate macro indices;
  # mode 1 additionally flips both fine bits in the signed leading corner.
  cc=[((0,0,0,1,-1),(1,0,1,2,1),(0,1,2,0,1)),
      ((0,1,1,2,1),(0,0,2,0,1),(1,0,0,1,1)),
      ((1,0,2,0,-1),(0,1,0,1,1),(0,0,1,2,1))]
  for bit in range(2):
   for t in product(range(d),repeat=3):
    V=[linear((s,L(a,b^bit,c^bit,t[i],t[j]))for b,c,i,j,s in cc[a])for a in range(3)]
    emit(math.prod(w[i]for i in t),*V,slot='mixed')
  # Independently certify the exact 2x2 subword incl. transposition and sign.
  for a,b,c in product(range(4),repeat=3):
   assert sum(x[a]*y[b]*p[c] for x,y,p in zip(u,v,z))==(a%2==b//2 and b%2==c//2 and c%2==a//2)
  for i,j in product(range(d),repeat=2):
   if i==j and w[i]>0:
    for a,b,c in product(range(2),repeat=3):
     A=L(0,b,a,i,j);B=L(1,c,b,i,j);C=L(2,a,c,i,j)
     if a==b==c:
      emit(1,A,B,C,slot='positive-diagonal')
      emit(1,A,B,C,slot='positive-diagonal')
     else:emit(1 if a!=c else -1,A,B,C,slot='positive-diagonal')
    continue
   # (row,col) order 00,10,01,11
   for P in zip(u,v,z):
    Q=[]
    for a,m0 in enumerate(P):
     Q.append(linear(((p if a!=2 or b==c else -p),L(a,b,c,i,j))for t,p in enumerate(m0)for b,c in [(t%2,t//2)]))
    emit(-w[i]*w[j],*Q,slot='local')
  assert terms==R and f.read()==''
  for X,Z in zip(M,Y):
   for i,j in product(range(n),repeat=2):
    true=[0,0,0,0]
    for k in range(n):
     for b,v in enumerate(matmul(X[0][i*n+k],X[1][k*n+j])):true[b]+=v
    assert true==Z[i*n+j]
  # Check the formal rewrite on independent scalar representatives
  # satisfying only the row+column-induced linear balance for fixed i.
  # These sanity checks are supplemental to the displayed formal expansion.
  num=0
  for sg in (-1,1):
   for di in product((-1,0,2),repeat=3):
    for P0 in product((-1,1),repeat=3):
     ww=[1,1,1,-1] if sg==-1 else [1,1,-1,-1]
     P1=(3,1,-2);P2=(0,-2,1)
     S=[P0,P1,P2,tuple(-2*sg*di[a]-ww[0]*P0[a]-ww[1]*P1[a]-ww[2]*P2[a] for a in range(3))]
     S[-1]=tuple(ww[3]*v for v in S[-1])
     u0=sum(w*math.prod(p[a]+di[a]for a in range(3))for p,w in zip(S,ww))
     rhs=sum(w*(math.prod(p)+sum(di[a]*p[(a+1)%3]*p[(a+2)%3]for a in range(3)))for p,w in zip(S,ww))+(1-7*sg)*math.prod(di)
     assert u0==rhs;num+=1
  print(json.dumps(dict(n=n,count=terms,body_sha=hsh.hexdigest(),nonzero_word_coefficients=raw_coeff,slots=bcount,independent_tree_inverse_checks=6*n*n//4,noncommuting_outputs=len(M)*n*n,repeat_sanity=num,all_exact=True),sort_keys=True))
if __name__=='__main__':go(sys.argv[1])
