"""Reconstruct and exactly verify univariate deformations of F432."""
from fractions import Fraction as Q
from itertools import product
from math import gcd,lcm,isqrt,prod
from pathlib import Path
import json
p=Path(__file__).parent
A=json.loads((p/'scout_F434_alt_63_long.json').read_text())
def trim(a):
 a=list(a)
 while a and not a[-1]:a.pop()
 return tuple(a)
def plus(a,b,sg=1):return trim((a[i]if i<len(a)else 0)+sg*(b[i]if i<len(b)else 0)for i in range(max(len(a),len(b))))
def mul(a,b):
 if not a or not b:return ()
 Q0=[Q(0)]*(len(a)+len(b)-1)
 for i,u in enumerate(a):
  for j,v in enumerate(b):Q0[i+j]+=u*v
 return trim(Q0)
def div(a,b):
 assert b
 Q0=[Q(0)]*max(0,len(a)-len(b)+1)
 while len(a)>=len(b):
  j=len(a)-len(b);v=a[-1]/b[-1];Q0[j]=v
  a=plus(a,[Q(0)]*j+[v*x for x in b],-1)
 return trim(Q0),a
def pgcd(a,b):
 while b:a,b=b,div(a,b)[1]
 return tuple(v/a[-1]for v in a)if a else ()
def plcm(a,b):
 d,r=div(mul(a,b),pgcd(a,b));assert not r
 return tuple(v/d[-1]for v in d)
def ev(a,x):return sum(u*x**i for i,u in enumerate(a))
def null1(M):
 U={};n=len(M[0])
 for x in M:
  p0=list(x)
  for j in range(n):
   if not p0[j]:continue
   if j not in U:
    v=p0[j];U[j]=[w/v for w in p0];break
   c=p0[j];p0=[w-c*v for w,v in zip(p0,U[j])]
 for j in range(n):
  if j in U:continue
  x=[Q(0)]*n;x[j]=Q(1)
  for i,s in sorted(U.items(),reverse=True):x[i]=-sum(s[k]*x[k]for k in range(i+1,n))
  yield x
cache={}
def inter(X,Y,p0,q0):
 if not any(Y):return ((),(Q(1),))
 K=tuple(Y)
 if K in cache:return cache[K]
 Z=sorted(zip(X,Y),key=lambda q:(abs(q[0]),q[0]))
 B=Z[:p0+1]
 W=[]
 for x,y in Z[p0+1:]:
  s=[prod(Q(x-t,t0-t)for t,_ in B if t!=t0)for t0,_ in B]
  W.append([y*x**j-sum(l*v*t**j for (t,v),l in zip(B,s))for j in range(q0+1)])
 if q0==0:D=(Q(1),)
 else:D=next(null1(W))
 assert D and all(ev(D,x)for x in X)
 N=();M=(Q(1),)
 for x,y in B:
  c=(y*ev(D,x)-ev(N,x))/ev(M,x)
  N=plus(N,tuple(c*t for t in M))
  M=mul(M,(-Q(x),Q(1)))
 assert all(ev(N,x)==y*ev(D,x)for x,y in Z)
 g=pgcd(N,D)
 N,s=div(N,g);assert not s
 D,s=div(D,g);assert not s
 N=tuple(x/D[-1]for x in N);D=tuple(x/D[-1]for x in D)
 cache[K]=N,D
 return N,D
def ds(m):
 s=set()
 for j in range(1,isqrt(abs(m))+1):
  if m%j==0:s|={j,abs(m)//j}
 return s
def roots(a):
 S=set()
 if not a:return S
 while not a[0]:
  S.add(Q(0));a=a[1:]
 if len(a)==1:return S
 d=lcm(*(x.denominator for x in a))
 for u,v in product(ds(int(a[0]*d)),ds(int(a[-1]*d))):
  for sign in (-1,1):
   r=Q(sign*u,v)
   if not ev(a,r):S.add(r)
 return S
def order(a,x):
 if not a:return 10**8
 if x=='inf':return 1-len(a)
 z=0
 while not ev(a,x):
  a,r=div(a,(-x,Q(1)));assert not r;z+=1
 return z
def rawfactor(s):
 return [[[ (list(a),list(b))for a,b in u]for u in t]for t in s]
OUT=[]
for r in A:
 if any(o is None for o in r['slots']):continue
 degrees=json.loads((p/'scout_F434_modular_degree.json').read_text())
 B=[[[inter(r['samples'],[Q(s[i][a][v])for s in r['slots']],*degrees[i][a][v])for v in range(8)]for a in range(3)]for i in range(17)]
 den=[]
 G=[]
 for a in range(3):
  d=(Q(1),)
  for s in B:
   for n,m in s[a]:d=plcm(d,m)
  den.append(d)
  G.append([[mul(n,div(d,m)[0])for n,m in s[a]]for s in B])
 D=mul(mul(*den[:2]),den[2]);checks=0
 print('denom candidates',list(map(len,den)),flush=True)
 for i,j,k in product(range(8),repeat=3):
  s=()
  for t in range(17):s=plus(s,mul(mul(G[0][t][i],G[1][t][j]),G[2][t][k]))
  assert s==trim(x*r['target'][64*i+8*j+k]for x in D)
  checks+=1
 print('max coefficient degrees',max(len(u)for s in B for a in s for q in a for u in q),'num/den profiles')
 from collections import Counter
 print(Counter((len(f)-1,len(g)-1)for s in B for a in s for f,g in a))
 V={'inf'}
 for s in B:
  for a in s:
   for f,g in a:V|={Q(x,y)for x in range(-8,9)for y in range(1,9)if y and (f and not ev(f,Q(x,y))or g and not ev(g,Q(x,y)))}
 found=[]
 for x in sorted(V,key=str):
  v=[sum(min(order(f,x)-order(g,x)for f,g in a)for a in s)for s in B]
  if max(v)>0:found.append((x,v))
 print(r['slopes'],r['free_mask_index'],'common denom degrees',[len(u)-1 for u in den],'rational points with vanishing atoms',found,flush=True)
 lambdas=[]
 for i,s in enumerate(B):
  l=(Q(1),);d=(Q(1),)
  for a in s:
   dn=(Q(1),)
   for n,m in a:dn=plcm(dn,m)
   g=()
   for n,m in a:
    v,r0=div(dn,m);assert not r0
    g=pgcd(g,mul(n,v))
   l=mul(l,g);d=mul(d,dn)
  h=pgcd(l,d);l,r0=div(l,h);assert not r0
  d,r0=div(d,h);assert not r0
  lambdas.append((l,d))
 print('whole-atom contents (numerator, denominator, degrees)',[(len(a)-1,len(b)-1)for a,b in lambdas],flush=True)
 for i,(l,d) in enumerate(lambdas):
  if len(l)>1:print(i,'possible algebraic vanishing numerator',l,flush=True)
 OUT.append(dict(slopes=r['slopes'],free_index=r['free_mask_index'],rational_factors=rawfactor(B),checked=checks,common_denominator=den,vanishing=found,whole_contents=lambdas))
(p/'verify_F434_alt_63_rational_curve.json').write_text(json.dumps(OUT,default=str,separators=(',',':'))+'\n')
