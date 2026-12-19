#!/usr/bin/env python3
"""A rational 3x14x12 tensor whose full Koszul rank misses its border rank."""
from fractions import Fraction as Q
import itertools,json,random,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"ultra-six-transverse-extensions"))
from transverse import *
def cross(x):a,b,c=x;return [[0,-c,b],[c,0,-a],[-b,a,0]]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def line(H,s):return dot(s,[dot(r,s)for r in H])
def assemble(a,b,c):
 m=len(b[0]);n=len(c[0]);return [[[sum(u[h]*v[i]*w[j]for u,v,w in zip(a,b,c))for j in range(n)]for i in range(m)]for h in range(3)]
def flat(T):
 A,B,C=T;m=len(A);n=len(A[0]);Z=[[0]*n for _ in range(m)]
 return [a+b+c for X,Y,W in [(Z,neg(C),B),(C,Z,neg(A)),(neg(B),A,Z)]for a,b,c in zip(X,Y,W)]
def main():
 Hs=[[[Q(-1),0,0],[0,0,Q(1,2)],[0,Q(1,2),0]],[[Q(-1),0,1],[0,0,Q(1,2)],[1,Q(1,2),-3]],[[0,0,Q(1,2)],[0,-1,0],[Q(1,2),0,-3]]]
 pars=[lambda t:(t,t*t,1),lambda t:(t,(t-1)**2+2,1),lambda t:(t*t+3,t,1)]
 assert not line(Hs[0],(0,1,0)) and not line(Hs[1],(0,1,0)) and line(Hs[2],(0,1,0))
 meet=(Q(3,2),Q(9,4),1);assert not line(Hs[0],meet) and not line(Hs[1],meet) and line(Hs[2],meet)
 a=[]
 for j in range(3):
  S=[pars[j](t)for t in range(-10,15)if all(line(H,pars[j](t))for l,H in enumerate(Hs)if l!=j)][:5]
  assert len(S)==5 and all(not line(Hs[j],v)for v in S)
  assert rank([[x*x,y*y,z*z,x*y,x*z,y*z]for x,y,z in S])==5
  a.extend(S)
 bridge=[(x,y,1)for x,y in itertools.product(range(-5,6),repeat=2)if all(line(H,(x,y,1))for H in Hs)][:2]
 a+=bridge;assert len(set(a))==17
 theta=[(1,1,1),None];u=[[line(H,s)for H in Hs]for s in bridge]
 for q in range(2,20):
  z=[q,q*q,q*q*q]
  K=[[h*v for h,v in zip(row,t)]for row,t in zip(u,[theta[0],z])]
  if all(K[0][i]*K[1][j]!=K[0][j]*K[1][i]for i,j in C(range(3),2)):
   theta[1]=z;break
 assert theta[1]
 rho=kernel(K)[0];assert all(rho)
 r=len(a);m=14;n=12;rest=[i for i in range(r)if i not in (0,5,10)]
 b=[[int(j==s)for s in rest]for j in range(r)]
 for s,i in enumerate((0,5,10)):
  b[i]=[-sum(b[l][j]for l in range(i+1,i+5))-sum(theta[h][s]*b[15+h][j]for h in range(2))for j in range(m)]
 rng=random.Random(631);J=list(range(r))
 for _ in range(1000):
  rng.shuffle(J)
  if all(rank([a[j]for j in J[t:t+3]])==3 for t in (0,3,6,9,12)):break
 else:raise RuntimeError("no transverse partition")
 c=[[0]*n for _ in range(r)]
 for s in range(5):
  i,j,k=J[3*s:3*s+3];c[i][2*s]=c[j][2*s+1]=c[k][2*s]=c[k][2*s+1]=1
 c[J[15]][10]=c[J[16]][11]=1
 H=[[[rho[t]*v for v in row]for row in K0]for t,K0 in enumerate(Hs)]
 H+=[[[sum(theta[h][k]*H[k][i][j]for k in range(3))for j in range(3)]for i in range(3)]for h in range(2)]
 g=next([1,t,t*t] for t in range(35)if all(dot([1,t,t*t],v)for v in a))
 X=[]
 for i,s in enumerate(a):
  M=cross(s);N=H[min(i//5,2)] if i<15 else H[3+i-15]
  w=[-dot(row,s)for row in N]
  P0,inds=pivot(hcat(M+[g],[[z]for z in w+[0]]))
  assert inds==[0,1,2]
  x=[q[-1]for q in P0];assert dot(g,x)==0 and [dot(row,x)for row in M]==w;X.append(x)
 S=[[sum(x[i]*v[j]for x,v in zip(X,b))for j in range(m)]for i in range(3)]
 assert rank(S)==2
 A=[[x*y for x in u for y in v]for u,v in zip(a,b)];assert rank(A)==r
 A0=list(itertools.chain(*S));assert rank(A+[A0])==r+1
 T=assemble(a,b,c);F=flat(T);assert rank(F)==2*r
 for v in range(1,2*r+2):
  U=[[[t+(v*S[i][j]if k==0 else 0)for k,t in enumerate(row)]for j,row in enumerate(Y)]for i,Y in enumerate(T)]
  G=flat(U)
  if rank(G)==2*r:break
 else:raise RuntimeError("no valid perturbation")
 assert rank(tr(F)+tr(G))==2*r
 print(json.dumps({"shape":[3,m,n],"r":r,"koszul_rank":2*r,"certified_border_rank_lower":r+1,"explicit_rank_upper":r+2,"bridge_points":bridge,"bridge_weights":theta,"conic_relation":rho,"rank_two_slice":S,"perturbation":v,"a":a,"b":b,"c":c},default=str,indent=2))
if __name__=="__main__":main()
