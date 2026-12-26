from fractions import Fraction as F
import random,json
rng=random.Random(6319);c=0
for d in range(3,14):
 for q in range(1,d):
  for i in range(8):
   t=[F(rng.randrange(-4,5),9) for _ in range(d-1)];s=sum(x*x for x in t)
   u=[(1-s)/(1+s)]+[2*x/(1+s) for x in t]
   assert sum(x*x for x in u)==1
   x=u[:q];S=sum(y*y for y in x)
   if S==1:continue
   M=[[F(a==b)-x[a]*x[b] for b in range(q)] for a in range(q)]
   N=[[F(a==b)+x[a]*x[b]/(1-S) for b in range(q)] for a in range(q)]
   assert all(sum(M[a][k]*N[k][b] for k in range(q))==int(a==b) for a in range(q) for b in range(q));c+=q*q
   assert sum(x[a]*N[a][b]*x[b] for a in range(q) for b in range(q))==S/(1-S);c+=1
   eps=F(1,9);b=[-1,1][i%2];z=[F(rng.randrange(-4,5),5) for _ in range(d)];ip=sum(a*b0 for a,b0 in zip(u,z));z=[a-ip*b0 for a,b0 in zip(z,u)]
   v=[b*4*eps*a+zz for a,zz in zip(u,z)]; assert sum(a*bb for a,bb in zip(u,v))==b*4*eps;c+=1
   g=[F(rng.randrange(-5,6)) for _ in range(d)];h=[F(rng.randrange(-5,6)) for _ in range(d)];A=[[a*bb for bb in v] for a in u]
   y=[sum(a*bb for a,bb in zip(row,g)) for row in A];z2=[sum(A[a][j]*h[a] for a in range(d)) for j in range(d)];den=sum(a*bb for a,bb in zip(h,y));yy=sum(a*a for a in y)
   if yy:
    Ay=[sum(a*bb for a,bb in zip(row,y)) for row in A];assert sum(a*bb for a,bb in zip(y,Ay))/yy==b*4*eps;c+=1
   if den:assert all(y[a]*z2[j]/den==A[a][j] for a in range(d) for j in range(d));c+=d*d
print(json.dumps({'exact_controls':c},sort_keys=True))
