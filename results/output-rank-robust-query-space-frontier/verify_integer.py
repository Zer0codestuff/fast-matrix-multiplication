import random,json
random.seed(1049)
def mm(A,B):return [[sum(x*y for x,y in zip(row,col))for col in zip(*B)]for row in A]
def eye(n):return [[int(i==j)for j in range(n)]for i in range(n)]
controls=queries=light=ranklift=0
for n in range(3,10):
 R=L=[[1+int(i==j)for j in range(n)]for i in range(n)]
 for t in range(300):
  X=[[random.randint(-100,100)for _ in range(n)]for i in range(n)]
  Y=[[random.randint(-100,100)for _ in range(n)]for i in range(n)]
  u=[random.randint(1,7)for i in range(n)];v=[random.randint(1,7)for j in range(n)]
  M=[[a*b for b in v]for a in u];XR=mm(X,R);LY=mm(L,Y)
  D=[[M[i][j]-XR[i][j]-LY[i][j]for j in range(n)]for i in range(n)]
  A=[X[i]+L[i]+eye(n)[i]for i in range(n)];B=R+Y+D;assert mm(A,B)==M
  Xq={(i,j)for i in range(n)for j in range(n)if random.randrange(8)==0}
  Yq={(i,j)for i in range(n)for j in range(n)if random.randrange(8)==0}
  Dq={(i,j)for i in range(n)for j in range(n)if random.randrange(5)==0}
  I={i for i in range(n)if sum(a==i for a,b in Xq)+sum(a==i for a,b in Dq)>1}
  J={j for j in range(n)if sum(b==j for a,b in Yq)+sum(b==j for a,b in Dq)>1}
  U=[u[i]if i in I else random.randint(1,7)for i in range(n)];V=[v[j]if j in J else random.randint(1,7)for j in range(n)]
  M1=[[a*b for b in V]for a in U]
  dX=[[0]*n for _ in range(n)];dY=[[0]*n for _ in range(n)]
  for j in range(n):
   if j in J:continue
   obs=[i for i in I if (i,j)in Dq];assert len(obs)<=1
   if obs:
    i=obs[0];k=next(k for k in range(n)if (k,j)not in Yq and L[i][k]==1)
    dY[k][j]=M1[i][j]-M[i][j];light+=1
  LdY=mm(L,dY)
  for i in range(n):
   if i in I:continue
   obs=[j for j in range(n)if (i,j)in Dq];assert len(obs)<=1
   if obs:
    j=obs[0];k=next(k for k in range(n)if (i,k)not in Xq and R[k][j]==1)
    dX[i][k]=M1[i][j]-M[i][j]-LdY[i][j];light+=1
  X1=[[X[i][j]+dX[i][j]for j in range(n)]for i in range(n)]
  Y1=[[Y[i][j]+dY[i][j]for j in range(n)]for i in range(n)]
  assert all(X1[i][j]==X[i][j]for i,j in Xq)and all(Y1[i][j]==Y[i][j]for i,j in Yq)
  XR1=mm(X1,R);LY1=mm(L,Y1)
  D1=[[M1[i][j]-XR1[i][j]-LY1[i][j]for j in range(n)]for i in range(n)]
  assert all(D1[i][j]==D[i][j]for i,j in Dq)
  assert mm([X1[i]+L[i]+eye(n)[i]for i in range(n)],R+Y1+D1)==M1
  # Exact log ratio numerator bound |2<x,shift>+||shift||²|
  orig=sum(a*a for Q in (X,Y) for row in Q for a in row)
  sh=sum(a*a for Q in (X1,Y1) for row in Q for a in row)
  delta=max(abs(a)for Q in (dX,dY)for row in Q for a in row)
  assert abs(sh-orig)<=2*n*n*(200*delta+delta*delta)
  p=1009
  P=[[z%p for z in row]for row in mm(A,B)]
  assert [[z if 2*z<p else z-p for z in row]for row in P]==M
  queries+=len(Xq)+len(Yq)+len(Dq);ranklift+=1;controls+=1
print(json.dumps({"literal_integer_transcript_shifts":controls,"queried_cells":queries,"actual_light_constraint_shifts":light,"exact_signed_modular_lifts":ranklift},sort_keys=True))
