#!/usr/bin/env python3
from fractions import Fraction as F
from math import sin,cos,pi,isqrt
from itertools import product
from functools import lru_cache
import random,json
zero=(F(0),F(0));one=(F(1),F(0))
def z(x,y=0):return(F(x),F(y))
def add(a,b):return(a[0]+b[0],a[1]+b[1])
def sub(a,b):return(a[0]-b[0],a[1]-b[1])
def sc(a,t):return(a[0]*t,a[1]*t)
def mul(a,b):return(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a):return(a[0],-a[1])
def norm(a):return(a[0]**2+a[1]**2)
def div(a,b):return sc(mul(a,conj(b)),1/norm(b))
def zpowers(a,d):
 P=[one]
 for k in range(d):P.append(mul(P[-1],a))
 return P
def esum(w,vals):
 v=zero
 for p,q in zip(w,vals):v=add(v,sc(q,p))
 return v
def inverse(A):
 n=len(A);B=[list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
 for i in range(n):
  j=next(j for j in range(i,n) if B[j][i]);B[i],B[j]=B[j],B[i]
  c=B[i][i];B[i]=[x/c for x in B[i]]
  for j in range(n):
   if j!=i:
    c=B[j][i]
    if c:B[j]=[x-c*y for x,y in zip(B[j],B[i])]
 return [row[n:] for row in B]
def pow2ceil(x):
 r=1
 while r<x:r*=2
 return r
def radius(j):return (F(1,4096),F(1,256),F(1,16))[j] if j<3 else 1-F(1,2**(j-2))
def degree(j):return (2,4,8)[j] if j<3 else 2**j*(2**(j+1)-1+j+6)
def tail(j):return F(1,2**(2**j-1))
def mass(j):return tail(j)-tail(j+1)
def radint(j):
 d=degree(j);L=2*d+1
 return pow2ceil(max(512*L*d,8/(radius(j+1)-radius(j))))
def cap(j):return radius(j)*(1+F(2,radint(j)))
@lru_cache(None)
def table(j):
 d=degree(j);L=2*d+1;R=radint(j)
 U=[z(round(R*cos(2*pi*h/L)),round(R*sin(2*pi*h/L))) for h in range(L)]
 assert len(set(U))==L
 P=[zpowers(x,d) for x in U]
 A=[[1]*L]
 for k in range(1,d+1):A.extend([[q[k][0] for q in P],[q[k][1] for q in P]])
 return U,inverse(A)
def nearest(x):return int((x+F(1,2))//1)
corrections=0;nodes=0;momentchecks=0
def prefix(x,t,J):
 global corrections,nodes,momentchecks
 vals=[];errs=[];ws=[]
 for j in range(J+1):
  d=degree(j);r=radius(j);R=radint(j);L=2*d+1;U,inv=table(j)
  D=t*r/R;c=z(nearest(x[0]/D),nearest(x[1]/D));f=sub(sc(x,1/D),c)
  assert all(abs(q)<=F(1,2) for q in f)
  b=[one]
  prev=[zpowers(e,d) for e in errs]
  for k in range(1,d+1):
   v=sc(esum(ws,[P[k] for P in prev]),-1/(mass(j)*r**k))
   corrections+=int(v!=zero);b.append(v)
  from math import comb
  fp=zpowers(f,d);rhs=[F(1)]
  for k in range(1,d+1):
   val=zero
   for l in range(k+1):val=add(val,sc(mul(fp[k-l],b[l]),comb(k,l)*R**l))
   rhs.extend(val)
  w=[sum(a*b for a,b in zip(row,rhs)) for row in inv]
  assert sum(w)==1 and min(w)>F(13,16*L)
  v=[sc(add(c,u),D) for u in U];e=[sc(sub(q,x),1/t) for q in v]
  assert max(map(norm,e))<=cap(j)**2<1
  pe=[zpowers(sc(q,1/r),d) for q in e]
  for k in range(1,d+1):assert esum(w,[P[k] for P in pe])==b[k]
  ws.extend(p*mass(j) for p in w);vals.extend(v);errs.extend(e);nodes+=len(v)
  P=[zpowers(q,d) for q in errs]
  assert sum(ws)==1-tail(j+1)
  for k in range(1,d+1):
   assert esum(ws,[p[k] for p in P])==zero;momentchecks+=1
 return vals,errs,[w/sum(ws) for w in ws]
ledgers=0
for j in range(80):
 assert radint(j)>=512*(2*degree(j)+1)*degree(j)
 assert cap(j)<=radius(j)+(radius(j+1)-radius(j))/4<radius(j+1)<1
 if j<12:assert mass(j)>=tail(j)/2
 if j<3:
  q=F(1,15) if j<2 else F(1,7)
  assert cap(j)/radius(j+1)<=q
  assert q**(degree(j)+1)/(mass(j+1)*(1-q))<=F(1,16)
 else:
  assert cap(j)/radius(j+1)<=1-F(1,2**j)
  assert degree(j)//2**j==2**(j+1)-1+j+6
  assert (j+(2**(j+1)-1)+1)-((2**(j+1)-1)+j+6)==-5
 ledgers+=1
def poly(q):return add(sub(add(zpowers(q,4)[4],sc(mul(q,q),3)),sc(q,5)),one)
fixtures=0;rational_checks=0
for x in [z(F(5,13),F(-2,17)),z(F(-7,11),F(5,19)),z(F(1,9))]:
 t=F(1,8);v,e,w=prefix(x,t,2)
 val=poly(x);err=[sub(poly(q),val) for q in v]
 assert esum(w,[poly(q) for q in v])==val
 assert esum(w,[mul(q,q) for q in err])==zero
 for a in [F(1,3),F(1,2),F(3,4)]:
  g=[div(one,sub(one,sc(q,a))) for q in e]
  diff=[sub(q,one) for q in g]
  bias=esum(w,diff)
  # Uniform Taylor tail through degree 8 bounds finite-prefix mean.
  assert norm(bias)<=(a**9/(1-a))**2
  # Exact unit circle geometric-series squared-error comparison.
  assert sum(p*norm(q) for p,q in zip(w,diff))<=a*a/(1-a*a)
  rational_checks+=1
 fixtures+=1
# Exact actual adaptive q1 reused twice as a stored value, then q2 conditional.
x=z(F(5,7));t=F(1,16);v,e,w=prefix(x,t,1)
truth=sc(mul(x,x),2);mean=zero;ps=F(0);pseudo=zero;vreal=F(0);vc=F(0);outcomes=0
for a,p in zip(v,w):
 y=mul(a,a);vv,ee,ww=prefix(y,t,1)
 for b,q in zip(vv,ww):
  out=add(b,mul(a,a));err=sub(out,truth);pp=p*q
  mean=add(mean,sc(out,pp));ps+=pp;pseudo=add(pseudo,sc(mul(err,err),pp))
  vreal+=pp*err[0]**2;vc+=pp*norm(err);outcomes+=1
assert ps==1 and mean==truth and pseudo==zero and 2*vreal==vc
# Formal ideal error 4xt*z1+2t²*z1²+t*z2
ideal=16*x[0]**2*t*t+4*t**4+t*t
assert vc<=ideal
lower_checks=0
for k in range(7):
 D=2**k;x=F(1,3)
 S=[z(F(a,D),F(b,D)) for a in range(-D,2*D+1) for b in range(-D,D+1) if norm(sub(z(F(a,D),F(b,D)),z(x)))<=1]
 assert len(S)<=16*4**k and all(norm(sub(q,z(x)))>=F(1,9*D*D) for q in S)
 lower_checks+=len(S)
print(json.dumps(dict(lower_grid_positions=lower_checks,shell_bound_ledgers=ledgers,actual_grid_nodes=nodes,nonzero_moment_corrections=corrections,exact_prefix_moments=momentchecks,polynomial_fixtures=fixtures,rational_function_tests=rational_checks,adaptive_reused_dag_outcomes=outcomes),sort_keys=True,indent=2))
