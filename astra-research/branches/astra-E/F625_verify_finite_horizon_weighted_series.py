#!/usr/bin/env python3
from pathlib import Path
from fractions import Fraction as Q
from random import Random
from collections import defaultdict
import json
from F623_Laurent_automaton_legality import Z,I,X,Rat,la,test,row,dot
P=Path(__file__).parent
def entries(r,p):
  if not r:return ()
  assert sum(x!=0 for x in r.q)==1
  lo=next(i for i,x in enumerate(r.q) if x)
  return tuple((i+p-lo,c/r.q[lo]) for i,c in enumerate(r.p) if c)
def bound(As,u,v):
 d=len(u)
 polynomials=u+v+[z for a,A in As for i,j,z in A]
 D=max(len(x.p)-len(x.q) for x in polynomials if x)
 p=max(0,-min(x.val() for x in polynomials if x))
 return 2*d*d*max(0,D)+2*d,p
def finit(As,u,v):
 d=len(u);N,p=bound(As,u,v);L=p*(N+2)+1
 M=[(a,[(i,j,entries(z,p)) for i,j,z in A]) for a,A in As]
 V=[entries(z,p) for z in v]
 def mult(x,A):
   Y=defaultdict(Q)
   for i,j,g in A:
    for k,c in x[i].items():
      for e,w in g:
        if e+k<L:Y[j,k+e]+=c*w
   y=[{} for _ in range(d)]
   for (j,e),a in Y.items():
     if a:y[j][e]=a
   return y
 def output(x,m):
   Y=defaultdict(Q);w=p*(m+2)
   for i in range(d):
    for k,c in x[i].items():
     for e,r in V[i]:
      if e+k<=w:Y[e+k]+=c*r
   return any(Y.values())
 def addechelon(B,y):
   yy={i*L+j:a for i,f in enumerate(y) for j,a in f.items()}
   while yy:
     j=min(yy);a=yy[j]
     if j not in B:B[j]=yy;return True
     z=B[j];c=a/z[j]
     for k,v in z.items():
       w=yy.get(k,0)-c*v
       if w:yy[k]=w
       else:yy.pop(k,None)
   return False
 X0=[([dict(entries(z,p)) for z in u],())]; maxdim=1
 for m in range(N+1):
   for x,w in X0:
      if output(x,m):return dict(legal=False,witness=list(w),cutoff=N,max_reachable_dimension=maxdim)
   if m==N:break
   B={};X1=[]
   for x,w in X0:
    for a,A in M:
       y=mult(x,A)
       if addechelon(B,y):X1.append((y,w+(a,)))
   X0=X1;maxdim=max(maxdim,len(X0))
 return dict(legal=True,cutoff=N,max_reachable_dimension=maxdim)
def rng_case(r,sz,good):
 w=[r.randrange(-1,2) for _ in range(sz)]
 A=[]
 for j in range(2):
   a=''
   exponent=r.randrange(0,2)
   E=[]
   for i in range(sz):
     for k in range(sz):
       co=r.randrange(-2,3)
       de=exponent+w[k]-w[i]
       if co:E.append((i,k,la({de:co})))
   A.append((str(j),E))
 u=[Z]*sz;u[0]=la({w[0]+(1 if good else -4):1})
 v=[la({-w[k]:1}) for k in range(sz)]
 return A,u,v
if __name__=='__main__':
 R=Random(625);checks=[]
 for m in range(18):
   A,u,v=rng_case(R,1+(m//2)%2,m%2==0)
   a=test(A,u,v);b=finit(A,u,v)
   assert a['legal']==b['legal']==(m%2==0),m
   if 'witness' in b:
      x=u
      for k in b['witness']:x=row(x,dict(A)[k],len(u))
      assert dot(x,v).val()<1
   checks.append([m,a,b])
 A=[('a',[(0,0,la({-1:1}))])]
 for D in (3,6,9,20):
   u=[la({D:1})];v=[I];a=finit(A,u,v)
   assert not a['legal'] and len(a['witness'])==D
   checks.append([D,'sharp linear dependence on D fixture',a])
 (P/'F625_FINITE_HORIZON_CROSSCHECK_EXACT.json').write_text(json.dumps(checks,indent=1)+'\n')
 print('exact fixtures',len(checks),'maximum verification horizon',max(q[2]['cutoff'] for q in checks),flush=True)
