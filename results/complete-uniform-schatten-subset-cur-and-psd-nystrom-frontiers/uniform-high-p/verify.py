#!/usr/bin/env python3
"""Exact finite noncommuting-word and uniform-exponent controls."""
from fractions import Fraction as F
import itertools, math, hashlib, json
from collections import Counter
C=Counter();Hdig=hashlib.sha256()
def ck(label,b,v=None):
 assert b,(label,v);C[label]+=1;Hdig.update((label+' '+repr(v)+'\n').encode())
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def diag(v):return [[F(x) if i==j else F(0) for j in range(len(v))] for i,x in enumerate(v)]
def T(a):return list(map(list,zip(*a)))
def mm(a,b):return [[sum(x*y for x,y in zip(u,v) if x and y) for v in zip(*b)] for u in a]
def plus(a,b):return [[x+y for x,y in zip(u,v)] for u,v in zip(a,b)]
def scale(a,s):return [[x*s for x in u] for u in a]
def sub(a,b):return plus(a,scale(b,-1))
def pw(a,k):
 x=eye(len(a))
 while k:
  if k&1:x=mm(x,a)
  k//=2
  if k:a=mm(a,a)
 return x
def tr(a):return sum(a[i][i] for i in range(len(a)))
def psd(a):
 while a:
  n=len(a)
  if any(a[i][i]<0 for i in range(n)):return False
  j=next((i for i in range(n) if a[i][i]>0),None)
  if j is None:return all(x==0 for u in a for x in u)
  rem=[i for i in range(n) if i!=j]
  a=[[a[i][k]-a[i][j]*a[j][k]/a[j][j] for k in rem] for i in rem]
 return True

for z,r,d,L,beta in [
 (2,1,[F(0),F(1,3),F(9)],F(1,5),F(2,5)),
 (3,2,[F(1,19),F(1,3),F(19)],F(1,5),F(2)),
 (5,1,[F(0),F(1,7),F(49)],F(1,8),F(1,8)),
 (9,2,[F(1,17),F(3,2),F(111)],F(1,8),F(1,2)),
 (13,2,[F(1,64),F(1,2),F(99)],F(1,16),F(1,16)),
 (17,2,[F(0),F(1,7),F(77)],F(1,8),F(1)),
 (21,1,[F(0),F(1,3),F(100)],F(1,8),F(1,8))]:
 n=len(d);h=math.ceil(F(z-1,2));w=[x**(z-1)+L**(z-1) for x in d]
 alpha=beta*L**(z-1);M=diag([x+beta for x in d]);Minv=diag([1/(x+beta) for x in d]);D=diag(d);W=diag(w)
 G=diag([0]*n)
 for v in [[F(1),F(2),F(-1)],[F(2),F(-1),F(3)]][:r]:
  G=plus(G,scale([[x*y for y in v] for x in v],alpha/(r*sum(wi*x*x for wi,x in zip(w,v)))))
 ck('literal_weighted_order',psd(sub(diag([alpha/wi for wi in w]),G)),(z,r))
 ck('noncommuting_case',mm(M,G)!=mm(G,M),(z,r))
 # At large h enumerate every word; reuse exact products along recursion.
 for u in ([F(1,3),F(1)] if h<=4 else [F(1)]):
  B=plus(M,scale(G,u));right=pw(Minv,h);acc=diag([0]*n)
  def walk(word,prod):
   global acc
   if len(word)==h:
    x=mm(prod,right);acc=plus(acc,x)
    ck('individual_word_norm_bound',psd(sub(diag([F(4)**h]*n),mm(T(x),x))),(z,r,u,word))
    return
   walk(word+(0,),mm(prod,M))
   walk(word+(1,),mm(prod,scale(G,u)))
  walk((),eye(n))
  ck('noncommuting_word_sum_exact',acc==mm(pw(B,h),right),(z,r,u))
  ck('uniform_integer_graph_bound',psd(sub(diag([F(16)**h]*n),mm(T(acc),acc))),(z,r,u))
  ck('uniform_fractional_power_ledger',psd(sub(scale(W,F(8)**(z-1)*(beta/L)**(z-1)),pw(B,z-1))),(z,r,u))
  ck('actual_derivative_uniform',tr(mm(pw(plus(D,scale(G,u)),z-1),G))<=8**(z-1)*r*beta**z,(z,r,u))
 ck('actual_integrated_uniform',tr(pw(plus(D,G),z))-tr(pw(D,z))<=z*8**(z-1)*r*beta**z,(z,r))

# Uniform finite-shape exact margin checks (powers, no root approximation).
for n in [64,128,256,1024,4096]:
 for r in [1,2,5,13]:
  if 4*r>n:continue
  for z in [1,2,3,5,9,16,32,64]:
   for eps in [F(0),F(1,128),F(1,8),F(1,4)]:
    delta=(1+eps)**(2*z)-1
    for m in [r,2*r,4*r,8*r,n//8,n//4,n//2,n]:
     if not r<=m<=n:continue
     c=F(1,16);gain=F(r,n)*F(n,2*m)**z
     small_delta=delta==0 or m**z*delta<=c**z*r*n**(z-1)
     small_exact=m**(z+1)<=c**(z+1)*r*n**z
     if small_delta and small_exact:
      ck('uniform_projection_lower_margin',gain-F(2*m,n)>delta,(n,r,m,z,eps))
     if small_delta and m<=c*n:
      ck('uniform_constrained_lower_margin',gain/2>delta,(n,r,m,z,eps))
     if delta:
      ck('uniform_count_not_below_rank',r*n**(z-1)*(1+eps)**(2*z)>=r**z*delta,(n,r,z,eps))
     ck('uniform_exact_count_not_below_rank',r*n**z>=r**(z+1),(n,r,z))
print(json.dumps({'controls':dict(sorted(C.items())),'evidence_sha256':Hdig.hexdigest()},sort_keys=True,indent=2))
