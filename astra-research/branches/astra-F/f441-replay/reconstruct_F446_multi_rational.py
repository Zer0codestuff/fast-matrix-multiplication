"""Exact Newton numerator reconstruction after two modular denominator scouts."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import gcd,isqrt,lcm,prod,factorial
from collections import Counter
import json,sys
from flint import fmpq as F, fmpq_mpoly_ctx
p=Path(__file__).parent
Ps=(1000003,1000033)
dim=int(sys.argv[1])if len(sys.argv)>1 else 5
R={}
for n in (p.parent/'f440-replay'/'F440_three_u_samples.jsonl',p/'F441_four_samples.jsonl',p/'F444_six_samples.jsonl',p/'F448_six_extra_samples.jsonl'):
 if not n.exists():continue
 for z in map(json.loads,n.read_text().splitlines()):
  u=tuple(z['u'])
  if any(u[dim:]):continue
  if len(u)<dim:u+=(0,)*(dim-len(u))
  R[u[:dim]]=z
D=[json.loads((p/f'scout_F446_modular_profiles_d{dim}_{k}.json').read_text())for k in Ps]
N=D[0]['N'];assert D[1]['N']==N
def simplex(s,d):
 if d==1:yield (s,);return
 for a in range(s+1):
  for z in simplex(s-a,d-1):yield (a,)+z
def grid(d):return [z for s in range(d+1)for z in simplex(s,dim)]
X=grid(N)
ctx=fmpq_mpoly_ctx.get(('u0','u1','u2','v1','v0','v2')[:dim],'lex')
U=ctx.gens()
zero=ctx.constant(0)
one=ctx.constant(1)
def f(q):return F(q.numerator,q.denominator)
def mp(D):return ctx.from_dict({k:f(v)for k,v in D.items()})
M=Ps[0]*Ps[1]
def rr(x):
 x%=M;lim=isqrt(M//2)
 if x<=lim:return Q(x)
 if M-x<=lim:return Q(x-M)
 a,b=M,x;c,d=0,1
 while abs(b)>lim:
  p0=a//b;a,b=b,a-p0*b;c,d=d,c-p0*d
 if not d or abs(d)>lim or gcd(abs(b),abs(d))!=1 or (b-x*d)%M:raise ValueError((x,b,d))
 return Q(b,d)
G=pow(Ps[0],-1,Ps[1])
def crt(x,y):
 return rr(x+Ps[0]*((y-x)*G%Ps[1]))
Slices=[]
for a in range(dim):
 H={}
 for x in X:
  k=tuple(x[j]for j in range(dim)if j!=a);H.setdefault(k,[]).append(x)
 Slices.append([sorted(z,key=lambda x:x[a])for z in H.values()])
def differences(W):
 for S in Slices:
  for K in S:
   arr=[W[k]for k in K]
   for k in K:
    W[k]=arr[0]
    arr=[y-x for x,y in zip(arr,arr[1:])]
 return W
Lb=[]
for a in range(dim):
 L=[one]
 for k in range(1,N+1):L.append(L[-1]*(U[a]-(k-1))/k)
 Lb.append(L)
Newton={x:prod(Lb[j][x[j]] for j in range(dim))for x in X}
vals={}
for w in X:
 vals[w]=[[[Q(v)for v in a]for a in t]for t in R[w]['slots']]
L=[];issues=[];hist=Counter()
for h in range(17):
 A=[]
 for j in range(3):
  B,C=(d['factors'][h][j]for d in D)
  if B is None or C is None:
   issues.append([h,j,'none modular']);A.append(None);continue
  if B[:2]!=C[:2]:
   issues.append([h,j,'different degree',B[:2],C[:2]]);A.append(None);continue
  d,e,b,*_=B
  c=C[2]
  bi=pow(b[0],-1,Ps[0]);ci=pow(c[0],-1,Ps[1])
  try:q=[crt(x*bi%Ps[0],y*ci%Ps[1])for x,y in zip(b,c)]
  except ValueError as u:
   issues.append([h,j,'CRT decode',str(u)]);A.append(None);continue
  den={u:v for u,v in zip(grid(d),q)if v}
  # Full denominator has no zero at sampled rational slot data.
  DV={x:sum(v*prod(t**k for t,k in zip(x,u))for u,v in den.items())for x in X}
  if not all(DV.values()):
   issues.append([h,j,'sample pole']);A.append(None);continue
  K=mp(den)
  factor=[]
  for t in range(16):
   dif=differences({x:DV[x]*vals[x][h][j][t]for x in X})
   bad=[(x,str(v))for x,v in dif.items()if sum(x)>e and v]
   if bad:
    issues.append([h,j,'failed exact high differences',t,bad[:2]]);break
   R=sum((Newton[x]*f(v)for x,v in dif.items()if v),zero)
   # Reduce individually, simplifying integral poles for proof.
   g=R.gcd(K)
   nz=R//g
   dz=K//g
   assert nz*g==R and dz*g==K
   if nz:
    k=dz.leading_coefficient();nz/=k;dz/=k
   else:dz=one
   factor.append([[[list(map(int,hh)),str(v)]for hh,v in z.to_dict().items()]for z in (nz,dz)])
  if len(factor)==16:
   hist[d,e]+=1; A.append(factor)
  else:A.append(None)
 L.append(A)
 print(h,'issues total',len(issues),flush=True)
print('polynomial degrees',hist,'issues',issues,flush=True)
(p/f'reconstruct_F446_multi_d{dim}_rational.json').write_text(json.dumps(dict(degree=N,issues=issues,factors=L),separators=(',',':'))+'\n')
