import itertools,random,json
from fractions import Fraction
random.seed(1030)
p=11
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
    d=A[i][j]%p;A[i]=[(a-d*b)%p for a,b in zip(A[i],A[r])]
  r+=1
  if r==m:break
 return r
def mm(A,B):return [[sum(x*y for x,y in zip(a,b))%p for b in zip(*B)]for a in A]
ranktests=masktests=graphs=charge=recovery=0
for n in range(1,5):
 C=[[pow((i-(n+j))%p,-1,p)for j in range(n)]for i in range(n)]
 for k in range(1,n+1):
  for I in itertools.combinations(range(n),k):
   for J in itertools.combinations(range(n),k):
    assert rank([[C[i][j]for j in J]for i in I])==k;ranktests+=1
 for z in range(300):
  Xq={(i,j)for i in range(n)for j in range(n)if random.randrange(3)==0}
  Yq={(i,j)for i in range(n)for j in range(n)if random.randrange(3)==0}
  Dq={(i,j)for i in range(n)for j in range(n)if random.randrange(2)==0}
  I={i for i in range(n)if sum(a==i for a,b in Xq)+sum(a==i for a,b in Dq)>n}
  J={j for j in range(n)if sum(b==j for a,b in Yq)+sum(b==j for a,b in Dq)>n}
  xs=[(i,j)for i in range(n)for j in range(n)if (i,j)not in Xq]
  ys=[(i,j)for i in range(n)for j in range(n)if (i,j)not in Yq]
  obs=sorted(Dq)
  W=[[C[b][j] if a==i else 0 for a,b in xs]+[C[i][a]if b==j else 0 for a,b in ys]for i,j in obs]
  r=rank(W)
  u=[random.choice((1,-1))for _ in range(n)];v=[random.choice((1,-1))for _ in range(n)]
  U=[u[i]if i in I else random.choice((1,-1))for i in range(n)]
  V=[v[j]if j in J else random.choice((1,-1))for j in range(n)]
  diff=[(u[i]*v[j]-U[i]*V[j])%p for i,j in obs]
  assert rank([w+[d]for w,d in zip(W,diff)])==r;masktests+=1
  # all sign completions agree on heavy factors; first selected edge constraints
  E={(i,j)for i in range(n)for j in range(n)if random.randrange(3)==0}
  unknown=[(0,i)for i in range(n)if i not in I and any(a==i for a,b in E)]+[(1,j)for j in range(n)if j not in J and any(b==j for a,b in E)]
  ok=0
  for signs in itertools.product((1,-1),repeat=len(unknown)):
   uu=u.copy();vv=v.copy()
   for (s,i),a in zip(unknown,signs):(uu if s==0 else vv)[i]=a
   ok+=all(uu[i]*vv[j]==u[i]*v[j]for i,j in E)
  assert ok*ok<=2**len(unknown);graphs+=1
  X=[[random.randrange(p)for j in range(n)]for i in range(n)];Y=[[random.randrange(p)for j in range(n)]for i in range(n)]
  XR=mm(X,C);LY=mm(C,Y);D=[[(u[i]*v[j]-XR[i][j]-LY[i][j])%p for j in range(n)]for i in range(n)]
  A=[X[i]+C[i]+[int(i==j)for j in range(n)]for i in range(n)]; B=C+Y+D; M=mm(A,B)
  assert M==[[u[i]*v[j]%p for j in range(n)]for i in range(n)]
  for b in range(1,n+1):
   F=[]
   for start in range(0,2*n-1,b):
    f=[0]*min(b,2*n-1-start)
    for h in range(3*n):
     for i in range(0,n,b):
      for j in range(0,n,b):
       if i+j>start+len(f)-1 or i+j+2*b-2<start:continue
       for a0 in range(i,min(i+b,n)):
        for b0 in range(j,min(j+b,n)):
         if start<=a0+b0<start+len(f):f[a0+b0-start]=(f[a0+b0-start]+A[a0][h]*B[h][b0])%p
    F+=f
   assert F==[sum(M[i][d-i]for i in range(n)if 0<=d-i<n)%p for d in range(2*n-1)]
   d=next(i for i,f in enumerate(F)if f)
   piv=[(i,d-i)for i in range(n)if 0<=d-i<n and M[i][d-i]]
   assert len(piv)==1
   i,j=piv[0];assert [[M[a][j]*M[i][c]*pow(M[i][j],-1,p)%p for c in range(n)]for a in range(n)]==M
   recovery+=1
for n in (2,3,5,8,16):
 for z in range(1000):
  u=[random.randint(1,20)for _ in range(random.randint(1,100))];end=len(u)
  while end:
   a=next((i for i in range(end-1,-1,-1)if end-i>=n*u[i]),None)
   if a is None:
    assert 2*n*sum(u[:end])>=end*end;break
   q=end-a;assert 4*n*sum(u[a:end])>=q*q
   end=a
  charge+=1
print(json.dumps({"cauchy_minors":ranktests,"transcript_light_mask":masktests,"selective_sign_graph":graphs,"reverse_greedy":charge,"chunk_recovery":recovery},sort_keys=True))
