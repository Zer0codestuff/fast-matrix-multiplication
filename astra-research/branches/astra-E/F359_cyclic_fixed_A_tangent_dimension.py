"""Fixed-leg rational local rigidity/tangent directions near the rank-74 Orly stock."""
from collections import defaultdict,Counter
from itertools import product,permutations
from fractions import Fraction
from math import lcm
from flint import nmod_mat,fmpq
from F258_stock_arithmetic_exact_beam import get
from F193_nine_column_exact_tangent_lift import rr
from F175_r45_independent_receiver_atlas import p
import json,time,sys,hashlib
def run(fn,fixed,prime,lift):
  t0=time.perf_counter();q,T=get(fn);d=[q[k]*q[(k+1)%3]for k in range(3)];r=len(T)
  a,b=(fixed+1)%3,(fixed+2)%3;vertex=b
  sig={};S=defaultdict(list)
  for t,U in enumerate(T):
     k=next(w for w in U[fixed]if w);sig[t]=k;S[tuple(w/k for w in U[fixed])].append(t)
  O={};P=[];cols=[];M0=d[0]*d[1]*d[2]
  src=[[[ (i,Fraction(str(w)))for i,w in enumerate(V)if w]for V in U]for U in T]
  for t,U in enumerate(src):
     p0,v0=U[a][0];P.append((p0,v0))
     for j in (a,b):
        l,m=[k for k in range(3)if k!=j]
        for i in range(d[j]):
           if j==a and i==p0:continue
           O[t,j,i]=len(cols);C=[];z=[0,0,0];z[j]=i
           for (u,s),(v,w) in product(U[l],U[m]):
              z[l]=u;z[m]=v;C.append(((z[0]*d[1]+z[1])*d[2]+z[2],s*w))
           cols.append(C)
  n=len(cols);N=nmod_mat(M0,n,prime)
  md=lambda w:w.numerator*pow(w.denominator,-1,prime)%prime
  for i,C in enumerate(cols):
     for j,w in C:N[j,i]=md(w)
  Z=[]
  def add_gauge(D):
     V={}
     for t,U in enumerate(src):
        p0,w0=P[t];a0=D.get((t,a,p0),0)/w0
        for j in (a,b):
          W=dict(U[j]);coef=1 if j==a else -1
          for i in range(d[j]):
             if j==a and i==p0:continue
             w=D.get((t,j,i),0)-a0*coef*W.get(i,0)
             if w:V[O[t,j,i]]=w
     if V:Z.append(V)
  for u,v in product(range(q[vertex]),repeat=2):
      J={}
      for t,U in enumerate(src):
         for x,w in U[b]:
            if x//q[fixed]==v:J[t,b,u*q[fixed]+x%q[fixed]]=w
         for x,w in U[a]:
            if x%q[vertex]==u:J[t,a,x//q[vertex]*q[vertex]+v]=-w
      add_gauge(J)
  for L in S.values():
     for t,u in permutations(L,2):
        add_gauge({**{(t,a,i):w for i,w in src[u][a]},**{(u,b,i):-Fraction(str(sig[t]/sig[u]))*w for i,w in src[t][b]}})
  W=nmod_mat(n,len(Z),prime)
  for j,U in enumerate(Z):
     for i,w in U.items():W[i,j]=md(w)
  assert not any((N*W).entries())
  g=W.rank()
  print('matrix',fixed,n,M0,'variables per free leg',[d[a],d[b]],'groups',Counter(map(len,S.values())),'known projected gauges',g,'start rank',time.perf_counter()-t0,flush=True)
  if lift:
     K,k=N.nullspace();j=n-k
  else:j=N.rank();k=n-j;K=None
  R=dict(stock=fn,shape=q,fixed=fixed,prime=prime,source_rank=r,variables=n,dense_rows=M0,sparse_entries=sum(map(len,cols)),known_gauge_rank_lower=g,jacobian_rank_lower=j,tangent_nullity_upper=k,excess_upper=k-g,
         fixed_groups=Counter(map(len,S.values())),exact_tangent=[])
  if lift:
    exact=[]
    for h in range(k):
       try:L=[(i,rr(a0,prime))for i in range(n)if (a0:=int(K[i,h]))]
       except ValueError:continue
       X=defaultdict(Fraction)
       for i,x in L:
          for u,v in cols[i]:X[u]+=v*x
       if any(X.values()):continue
       exact.append(L)
    R['exact_lift_count']=len(exact);R['exact_tangent']=[[(i,str(w))for i,w in U]for U in exact]
    R['exact_nullity']=k if len(exact)==k else None
  R['seconds']=time.perf_counter()-t0
  R['scope']='Normalize one free coordinate per product by exact reciprocal term gauge, fix the given leg, then sparse Jacobian lower rank modulo a good prime. Known gauges from physical index between the free legs and entire common-fixed-factor packet GL. No global rank lower bound.'
  (p/f'F359-ORLY74-CYCLIC-FIXED-LEG-TANGENT-{fixed}-p{prime}.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
  print({k:v for k,v in R.items()if k!='exact_tangent'},flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),bool(int(sys.argv[4])))
