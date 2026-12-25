import random,json,itertools
from fractions import Fraction
random.seed(1109)
graphs=samples=tags=completion=0
for n in range(2,12):
 for tr in range(220):
  E={(i,j)for i in range(n)for j in range(n)if random.randrange(3)==0}
  l=len(E)
  if not l:continue
  D=__import__('math').isqrt(l)
  if D*D<l:D+=1
  rd=[sum(a==i for a,b in E)for i in range(n)]
  cd=[sum(b==j for a,b in E)for j in range(n)]
  H1={(i,j)for i,j in E if rd[i]<=D}
  H2={(i,j)for i,j in E if cd[j]<=D}
  if 4*len(H1)>=l:G=H1
  elif 4*len(H2)>=l:G={(j,i)for i,j in H2}
  else:G={(i,j)for i,j in E if rd[i]>D and cd[j]>D}
  assert 4*len(G)>=l and max(sum(a==i for a,b in G)for i in range(n))<=D
  graphs+=1
  for s0 in range(1,n+1):
   theta=min(Fraction(1,4),Fraction(s0,4*D))
   expected=0
   for i in range(n):
    di=sum(a==i for a,b in G)
    t=theta*di
    lo=t.numerator//t.denominator;hi=lo+(t.denominator!=1)
    assert 0<=lo<=hi<=min(s0,di)
    if di:
     # each edge inclusion probability exactly theta
     assert (lo*(hi-t)+hi*(t-lo))/di==theta if hi!=lo else Fraction(lo,di)==theta
    expected+=t
   assert expected==theta*len(G)
   samples+=1
def mm(A,B):return [[sum(x*y for x,y in zip(row,col))for col in zip(*B)]for row in A]
def eye(n):return [[int(i==j)for j in range(n)]for i in range(n)]
for n in range(2,8):
 for k in range(1,n+1):
  for z in range(8):
   L=[[random.choice((-1,1))for j in range(k)]for i in range(n)]
   R=[[random.choice((-1,1))for j in range(n)]for i in range(k)]
   U=[[random.choice((-1,1))for j in range(k)]for i in range(n)]
   V=[[random.choice((-1,1))for j in range(n)]for i in range(k)]
   UR=mm(U,R);LV=mm(L,V);M=[[a+b for a,b in zip(row,row2)]for row,row2 in zip(UR,LV)]
   C=[[1+int(i==j)for j in range(n)]for i in range(n)]
   X=[[random.randint(-1000,1000)for j in range(n)]for i in range(n)]
   Y=[[random.randint(-1000,1000)for j in range(n)]for i in range(n)]
   XR=mm(X,C);LY=mm(C,Y);D0=[[M[i][j]-XR[i][j]-LY[i][j]for j in range(n)]for i in range(n)]
   A=[X[i]+C[i]+eye(n)[i]for i in range(n)]+[eye(n)[i]+[0]*2*n for i in range(n)]+[[0]*n+eye(n)[i]+[0]*n for i in range(n)]
   B=[C[i]+[0]*2*n for i in range(n)]+[Y[i]+eye(n)[i]+[0]*n for i in range(n)]+[D0[i]+[0]*n+eye(n)[i]for i in range(n)]
   sc=2**20
   A=[[z*(sc if i<n else 1)for z in row]for i,row in enumerate(A)]
   B=[[z*(sc if j<n else 1)for j,z in enumerate(row)]for row in B]
   P=mm(A,B)
   assert [row[:n]for row in P[:n]]==[[sc*sc*z for z in row]for row in M]
   assert all(abs(P[i][j])<=sc*sc for i in range(3*n)for j in range(3*n)if i>=n or j>=n)
   completion+=1
   J=random.sample(range(n),random.randint(1,n))
   R0=[[row[j]for j in J]for row in R]
   G=mm(R0,list(map(list,zip(*R0))))
   assert sum(G[i][i]for i in range(k))==k*len(J)
   tags+=1
print(json.dumps({"literal_graph_orientation":graphs,"row_sample_inclusion":samples,"scaled_integer_completion":completion,"tag_gram_trace":tags},sort_keys=True))
