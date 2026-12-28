import json,itertools,random
P=1009
rng=random.Random(243)
def inv(x): return pow(x%P,-1,P)
def zero(m,n):return [[0]*n for _ in range(m)]
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def tr(a):return list(map(list,zip(*a)))
def add(a,b):return [[(x+y)%P for x,y in zip(r,s)] for r,s in zip(a,b)]
def sc(a,t):return [[x*t%P for x in r] for r in a]
def mm(a,b):return [[sum(x*y for x,y in zip(r,s))%P for s in zip(*b)] for r in a]
def outer(a,b):return [[x*y%P for y in b] for x in a]
def rank(A):
 a=[r[:] for r in A]; m=len(a);n=len(a[0]);i=0
 for j in range(n):
  h=next((k for k in range(i,m) if a[k][j]%P),None)
  if h is None:continue
  a[h],a[i]=a[i],a[h];a[i]=[x*inv(a[i][j])%P for x in a[i]]
  for k in range(i+1,m):
   c=a[k][j];a[k]=[(x-c*y)%P for x,y in zip(a[k],a[i])]
  i+=1
  if i==m:break
 return i
def inverse(A):
 n=len(A); a=[r+s for r,s in zip(A,eye(n))]
 for i in range(n):
  k=next(k for k in range(i,n) if a[k][i]%P)
  a[i],a[k]=a[k],a[i];a[i]=[x*inv(a[i][i])%P for x in a[i]]
  for k in range(n):
   if k==i:continue
   c=a[k][i];a[k]=[(x-c*y)%P for x,y in zip(a[k],a[i])]
 return [r[n:] for r in a]
def put(A,B,rr,cc):
 for i,r in enumerate(B):
  A[i+rr][cc:cc+len(r)]=r
def sub(A,rr,cc,m,n):return [r[cc:cc+n] for r in A[rr:rr+m]]
def flat(a):return [x for M in a for r in M for x in r]
def mv(x,J,e):# moments rows
 ans=[x[:]]
 for i in range(1,e):ans.append(mm([ans[-1]],J)[0])
 return ans
def kos(A,B,C):
 n=len(A);Z=zero(n,n);blocks=[[Z,A,B],[sc(A,-1),Z,C],[sc(B,-1),sc(C,-1),Z]]
 return [sum((blk[i] for blk in row),[]) for row in blocks for i in range(n)]
def mulprod(list_):
 ans=1
 for x in list_:ans=ans*x%P
 return ans
def dual(vals,weights,r):
 m=len(vals);D=[[weights[j]*pow(vals[j],i,P)%P for j in range(r)]for i in range(r)]
 return inverse(D)+zero(m-r,r)
def interpolate_low(ts,vs,k):
 # Exact Lagrange coefficients through k, given all samples + degree bound.
 poly=[1]
 for t in ts:
  p=[0]*(len(poly)+1)
  for i,x in enumerate(poly):p[i]=(p[i]-t*x)%P;p[i+1]=(p[i+1]+x)%P
  poly=p
 accum=[[0]*len(vs[0]) for _ in range(k+1)]
 for t,v in zip(ts,vs):
  q=[0]*(len(poly)-1);q[-1]=poly[-1]
  for i in range(len(q)-2,-1,-1):q[i]=(poly[i+1]+t*q[i+1])%P
  assert (poly[0]+t*q[0])%P==0
  wt=inv(mulprod([(t-u)%P for u in ts if u!=t]))
  for i in range(k+1):
   w=q[i]*wt%P
   accum[i]=[(a+w*b)%P for a,b in zip(accum[i],v)]
 return accum
counts=dict(cases=0,base_koszul=0,adjugate_kernel=0,moment_checks=0,rank_terms=0,arc_entries=0,polynomial_low_coefficients=0,negative_checks=0)
for e,f,d in [(1,1,0),(2,1,0),(1,3,0),(3,3,0),(1,1,1),(2,2,1),(3,1,2),(2,3,2),(2,2,3)]:
 n=e+f+d+1;m=e+f+1;counts['cases']+=1
 A=zero(n,n);B=zero(n,n)
 AH=[r+[0] for r in eye(e)];BH=[[0]+r for r in eye(e)]
 AV=eye(f)+[[0]*f];BV=[[0]*f]+eye(f)
 put(A,AH,0,0);put(B,BH,0,0);put(A,AV,e+d,e+1+d);put(B,BV,e+d,e+1+d)
 J=[[int(j==i+1) for j in range(d)] for i in range(d)]
 if d:put(A,eye(d),e,e+1);put(B,J,e,e+1)
 x=[rng.randrange(P) for _ in range(d)];y=[rng.randrange(P) for _ in range(d)]
 h=[rng.randrange(P) for _ in range(e+f-1)]
 H=[[h[i+j] for j in range(f)]for i in range(e)]
 C=zero(n,n);put(C,H,0,e+1+d)
 if d:
  put(C,mv(x,J,e),0,e+1);put(C,tr(mv(y,tr(J),f)),e,e+1+d);put(C,mm(J,J),e,e+1)
 assert rank(kos(A,B,C))==2*n;counts['base_koszul']+=1
 assert rank([r+s for r,s in zip(A,B)])==n and rank(A+B)==n
 for l in [1,2,3,5,7]:
  k=[pow(l,e-i,P) for i in range(e+1)]+[0]*(d+f)
  w=[0]*(e+d)+[pow(l,f-i,P) for i in range(f+1)]
  M=add(A,sc(B,-l))
  assert rank(M)==n-1 and mm(M,tr([k]))==zero(n,1) and mm([w],M)==zero(1,n)
  assert mm(C,tr([k]))==zero(n,1) and mm([w],C)==zero(1,n)
  counts['adjugate_kernel']+=4
 if e>1 and f>1:
  Cbad=[r[:] for r in C];Cbad[1][e+1+d]=(Cbad[1][e+1+d]+1)%P
  assert rank(kos(A,B,Cbad))>2*n;counts['negative_checks']+=1
 vals=list(range(2,m+2));mus=[inv(mulprod([a-b for b in vals if a!=b])) for a in vals]
 a=[[pow(v,i,P) for i in range(e)]for v in vals];dd=[[mu*pow(v,i,P)%P for i in range(f)]for v,mu in zip(vals,mus)]
 cc=dual(vals,[1]*m,e+1);bb=dual(vals,mus,f+1)
 for i in range(m-1):assert sum(mu*pow(v,i,P) for v,mu in zip(vals,mus))%P==0;counts['moment_checks']+=1
 Z=dual(vals,mus,e+f-1)
 Kpow=4*d+1
 def arc(t,detail=False):
  s=pow(t,Kpow,P);Kinv=None
  R=zero(d,d)
  if d:
   R=add(J,[[((i+1)*t)%P if i==j else 0 for j in range(d)]for i in range(d)])
   K=add(mm(R,R),sc(eye(d),t));D=mulprod([K[i][i] for i in range(d)])
   if D==0:return None
   Kinv=inverse(K);X=mv(x,R,e);Y=tr(mv(y,tr(R),f))
   HC=add(H,sc(mm(mm(X,Kinv),Y),-1))
  else:D=1;HC=H
  seq=HC[0]+[r[-1] for r in HC[1:]]
  assert HC==[[seq[i+j] for j in range(f)]for i in range(e)]
  z=[r[0] for r in mm(Z,tr([seq]))]
  assert [sum(mu*pow(v,i,P)*zz for mu,v,zz in zip(mus,vals,z))%P for i in range(e+f-1)]==seq
  result=[zero(n,n) for _ in range(3)];terms=[]
  for ar,br,cr,dr,v,zz in zip(a,bb,cc,dd,vals,z):
   u=ar+[0]*d+[s*b%P for b in br];w=[s*c%P for c in cr]+[0]*d+dr
   T=sc(outer(u,w),inv(s));parts=[T,sc(T,v),sc(T,s*zz)]
   result=[add(R0,part) for R0,part in zip(result,parts)]
   if detail:assert rank(T)==1;terms.append(parts);counts['rank_terms']+=1
  if d:
   for M,Bank in zip(result,[eye(d),R,K]):put(M,Bank,e,e+1)
  ideal=[ [r[:] for r in A],[r[:] for r in B],zero(n,n)]
  put(ideal[2],H,0,e+1+d)
  L=eye(n);Q=eye(n)
  if d:
   put(ideal[1],R,e,e+1);put(ideal[2],K,e,e+1);put(ideal[2],X,0,e+1);put(ideal[2],Y,e,e+1+d)
   LH=mm(X,Kinv);DH=mv(LH[0],R,e+1)
   DR=sc(mm(Kinv,Y),-1);LR=tr(mv(tr(DR)[0],tr(R),f+1))
   L1=eye(n);L2=eye(n);Q1=eye(n);Q2=eye(n)
   put(L1,LH,0,e);put(L2,LR,e,e+d);put(Q1,sc(DH,-1),0,e+1);put(Q2,sc(DR,-1),e+1,e+1+d)
   L=mm(L2,L1);Q=mm(Q1,Q2)
   # Literal regular spectral rank-one projector bank.
   if detail:
    for j in range(d):
     M=eye(d)
     for k in range(d):
      if j!=k:M=mm(M,sc(add(R,sc(eye(d),-t*(k+1))),inv(t*(j-k))))
     assert rank(M)==1
     T=zero(n,n);put(T,M,e,e+1);terms.append([T,sc(T,t*(j+1)),sc(T,(t*(j+1))**2+t)])
     counts['rank_terms']+=1
  result=[mm(mm(L,M),Q)for M in result]
  if detail:
   total=[zero(n,n)for _ in range(3)]
   for term in terms:
    actual=[mm(mm(L,M),Q)for M in term];total=[add(i,j)for i,j in zip(total,actual)]
   assert total==result and len(terms)==n;counts['arc_entries']+=3*n*n
  return flat([sc(add(M,sc(N,-1)),pow(D,4,P))for M,N in zip(result,ideal)])
 # All cleared differences have degree <= 2(4d+1)+8d+4(e+f)+3.
 deg=2*Kpow+8*d+4*(e+f)+3
 ts=[];vs=[]
 for t in range(1,P):
  res=arc(t,len(ts)<2)
  if res is None:continue
  ts.append(t);vs.append(res)
  if len(ts)==deg+1:break
 assert len(ts)==deg+1
 coeff=interpolate_low(ts,vs,4*d)
 assert all(not x for row in coeff for x in row)
 counts['polynomial_low_coefficients']+=len(coeff)*3*n*n
print(json.dumps(counts,sort_keys=True,indent=2))
