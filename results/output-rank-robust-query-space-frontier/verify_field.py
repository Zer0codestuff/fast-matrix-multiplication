import random,itertools,json,math
random.seed(2026)
p=101
def mod(x):return x%p
def mm(A,B):
 if not A:return []
 if len(B)==0:return [[] for _ in A]
 return [[sum(a*b for a,b in zip(row,col))%p for col in zip(*B)]for row in A]
def rank(A):
 A=[row.copy() for row in A]
 if not A:return 0
 m=len(A);n=len(A[0]);r=0
 for j in range(n):
  z=next((i for i in range(r,m)if A[i][j]%p),None)
  if z is None:continue
  A[z],A[r]=A[r],A[z];d=pow(A[r][j]%p,-1,p)
  A[r]=[a*d%p for a in A[r]]
  for i in range(m):
   if i!=r:
    d=A[i][j];A[i]=[(a-d*b)%p for a,b in zip(A[i],A[r])]
  r+=1
  if r==m:break
 return r
def inv(A):
 n=len(A)
 if not n:return []
 A=[row.copy()+[int(i==j)for j in range(n)]for i,row in enumerate(A)]
 for j in range(n):
  i=next(i for i in range(j,n)if A[i][j]);A[i],A[j]=A[j],A[i]
  d=pow(A[j][j],-1,p);A[j]=[x*d%p for x in A[j]]
  for i in range(n):
   if i!=j:
    d=A[i][j];A[i]=[(a-d*b)%p for a,b in zip(A[i],A[j])]
 return [row[n:]for row in A]
def zero(m,n):return [[0]*n for _ in range(m)]
def eye(n):return [[int(i==j)for j in range(n)]for i in range(n)]
controls=graphs=charge=fold=0
for n in range(2,10):
 C=[[pow((i-(n+j))%p,-1,p)for j in range(n)]for i in range(n)]
 for k in range(1,min(4,n//2)+1):
  L=[row[:k]for row in C];R=C[:k]
  for t in range(45):
   U=[[random.randrange(p) for _ in range(k)]for i in range(n)]
   Z=[[random.randrange(p)for j in range(n)]for _ in range(k)]
   UR=mm(U,R);LZ=mm(L,Z)
   M=[[(UR[i][j]+LZ[i][j])%p for j in range(n)]for i in range(n)]
   X=[[random.randrange(p)for j in range(n)]for i in range(n)]
   Y=[[random.randrange(p)for j in range(n)]for i in range(n)]
   XR=mm(X,C);LY=mm(C,Y);D=[[(M[i][j]-XR[i][j]-LY[i][j])%p for j in range(n)]for i in range(n)]
   A=[X[i]+C[i]+eye(n)[i]for i in range(n)]
   B=C+Y+D;assert mm(A,B)==M and rank(M)<=2*k
   AA=A+[eye(n)[i]+[0]*2*n for i in range(n)]+[[0]*n+eye(n)[i]+[0]*n for i in range(n)]
   BB=[C[i]+[0]*2*n for i in range(n)]+[Y[i]+eye(n)[i]+[0]*n for i in range(n)]+[D[i]+[0]*n+eye(n)[i]for i in range(n)]
   assert rank(AA)==rank(BB)==3*n and [row[:n]for row in mm(AA,BB)[:n]]==M
   controls+=1
   E={(i,j)for i in range(n)for j in range(n)if random.randrange(3)==0}
   rr=sum(min(k,sum(a==i for a,b in E))for i in range(n));cc=sum(min(k,sum(b==j for a,b in E))for j in range(n))
   assert max(rr,cc)+1e-10>=.25*min(len(E),k*math.sqrt(len(E)))
   for i in range(n):
    J=[b for a,b in E if a==i][:k]
    assert rank([[R[z][j]for z in range(k)]for j in J])==len(J)
   graphs+=1
   I=[];J=[]
   for i in range(n):
    if rank([M[a]for a in I+[i]])>len(I):I.append(i)
   MT=list(map(list,zip(*M)))
   for j in range(n):
    if rank([MT[b]for b in J+[j]])>len(J):J.append(j)
   d=len(I);s=random.randrange(d+1)
   # choose actual nonsingular s-minor greedily on full pivot intersection
   I0=[];J0=[]
   for z in range(s):
    candidate=next((a,b)for a in I if a not in I0 for b in J if b not in J0 and rank([[M[i][j]for j in J0+[b]]for i in I0+[a]])==z+1)
    I0.append(candidate[0]);J0.append(candidate[1])
   W=[[M[i][j]for j in J0]for i in I0]
   if s:
    F1=mm([[row[j]for j in J0]for row in M],inv(W));F2=[M[i]for i in I0];MC=mm(F1,F2)
   else:MC=zero(n,n)
   RES=[[(M[i][j]-MC[i][j])%p for j in range(n)]for i in range(n)]
   assert rank(RES)==d-s
   a=2*k-s
   # evaluate exact folded coefficients by windows/chunk pairs
   b=random.randint(1,n);nonzero=False
   for start in range(0,2*n-1,b):
    end=min(2*n-1,start+b);F=[[0]*(end-start)for _ in range(a)]
    for i0 in range(0,n,b):
     for j0 in range(0,n,b):
      if i0+j0>end-1 or i0+j0+2*b-2<start:continue
      for i in range(i0,min(n,i0+b)):
       for j in range(j0,min(n,j0+b)):
        if start<=i+j<end:
         for tt in range(a):F[tt][i+j-start]=(F[tt][i+j-start]+RES[i][j]*pow(2,tt*j,p))%p
    for tt in range(a):
     assert F[tt]==[sum(RES[i][z-i]*pow(2,tt*(z-i),p)for i in range(n)if 0<=z-i<n)%p for z in range(start,end)]
    nonzero|=any(map(any,F))
   assert nonzero==(d>s);fold+=1
for n in (4,8,16,24):
 for k in range(1,n//4+1):
  for z in range(100):
   u=[random.randint(1,30)for _ in range(random.randint(1,150))];end=len(u)
   while end:
    a=next((i for i in range(end-1,-1,-1)if (end-i)*k>=n*u[i]),None)
    if a is None:
     assert 2*n*sum(u[:end])>=k*end*end;break
    q=end-a;assert 4*n*sum(u[a:end])>=k*q*q
    end=a
   charge+=1
print(json.dumps({"literal_signal_and_full_rank":controls,"cauchy_graph":graphs,"folded_rank_residual_windows":fold,"generalized_reverse_charge":charge},sort_keys=True))
