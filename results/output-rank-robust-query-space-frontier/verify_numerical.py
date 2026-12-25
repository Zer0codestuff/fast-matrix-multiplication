from fractions import Fraction as F
import random,itertools,json
random.seed(1118)
def trans(A):return list(map(list,zip(*A)))
def mm(A,B):return [[sum(x*y for x,y in zip(row,col))for col in zip(*B)]for row in A]
def add(A,B):return [[a+b for a,b in zip(u,v)]for u,v in zip(A,B)]
def sub(A,B):return [[a-b for a,b in zip(u,v)]for u,v in zip(A,B)]
def sc(A,x):return [[a*x for a in row]for row in A]
def eye(n):return [[F(int(i==j))for j in range(n)]for i in range(n)]
def inv(A):
 n=len(A);A=[list(map(F,row))+eye(n)[i]for i,row in enumerate(A)]
 for j in range(n):
  k=next(i for i in range(j,n)if A[i][j]);A[j],A[k]=A[k],A[j];d=A[j][j];A[j]=[x/d for x in A[j]]
  for i in range(n):
   if i!=j:
    d=A[i][j];A[i]=[x-d*y for x,y in zip(A[i],A[j])]
 return [row[n:]for row in A]
def rand(m,n):return [[F(random.randint(-3,3))for _ in range(n)]for _ in range(m)]
ridge=core=mean=0
for n in range(2,7):
 for r in range(1,min(n,4)+1):
  for z in range(12):
   M=rand(n,n);Z=rand(r,n);lam=F(1,4)
   K=add(mm(Z,trans(Z)),sc(eye(r),lam))
   W=mm(mm(M,trans(Z)),inv(K));M0=mm(W,Z);E=sub(M,M0)
   assert mm(E,trans(Z))==sc(W,lam)
   J=[random.randrange(n)for _ in range(r+1)]
   S=mm(eye(n),[[F(2*int(i==j))for j in J]for i in range(n)])
   D=mm(S,trans(S));GS=mm(mm(Z,D),trans(Z));Q=inv(add(GS,sc(eye(r),lam)))
   FF=mm(mm(mm(mm(M,D),trans(Z)),Q),Z)
   assert sub(FF,M0)==mm(mm(mm(mm(E,sub(D,eye(n))),trans(Z)),Q),Z)
   ridge+=1
   I=list(set(random.randrange(n)for _ in range(r+1)));J=list(set(J))
   C=[[row[j]for j in J]for row in M];R=[M[i]for i in I]
   KC=inv(add(mm(trans(C),C),sc(eye(len(J)),lam)));KR=inv(add(mm(R,trans(R)),sc(eye(len(I)),lam)))
   PC=mm(mm(C,KC),trans(C));PR=mm(mm(trans(R),KR),R)
   total=[[F(0)]*n for _ in range(n)]
   for i,j in itertools.product(range(n),repeat=2):
    Khat=mm(mm(mm(mm(KC,trans([C[i]])),[[F(n*n)*M[i][j]]]),[[R[x][j]for x in range(len(R))]]),KR)
    approx=mm(mm(C,Khat),R)
    assert approx==sc(mm([[PC[a][i]]for a in range(n)],[[M[i][j]*x for x in PR[j]]]),n*n)
    total=add(total,sc(approx,F(1,n*n)))
    core+=1
   assert total==mm(mm(PC,M),PR);mean+=1
print(json.dumps({"ridge_regression_and_sample_identity":ridge,"literal_sampled_core":core,"exact_core_unbiased_means":mean},sort_keys=True))
