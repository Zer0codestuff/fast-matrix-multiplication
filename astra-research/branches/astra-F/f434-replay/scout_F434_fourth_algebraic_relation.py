"""Recognize the fourth normalized chart direction as an algebraic curve if low degree."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import json
p=Path(__file__).parent
qf=p.parent/'f428-replay'/'scout_F428_rank17_padic_reconstruct.py'
src=qf.read_text().split('rng=random.Random(428)')[0]
src=src.replace('return dict(status=\'continued to depth without exact rational reconstruction\',level=n,rank=len(C),free=F0,forced=fixed_free)','return dict(status=\'continued to depth without exact rational reconstruction\',level=n,rank=len(C),free=F0,forced=fixed_free,raw_lift=Y,modulus=M)')
H=globals().copy();H['__file__']=str(qf);exec(compile(src,str(qf),'exec'),H)
E=json.loads((p.parent/'f432-replay/verify_F432_uniform_split17.json').read_text())['eight_ordinary_Z_rank_17']
J=H['J'];U=H['U'];q=J['binary_slot_factors'];solver=H['solve_system']
e=E[0];R=e['nonzero_residual']
X=[R.get(str(256*u+16*v+w),0)for u,v,w in product(*U)]
def lll(M):
 B=[list(map(int,a))for a in M]
 def dot(u,v):return sum(x*y for x,y in zip(u,v))
 def gs():
  S=[];D=[];mu=[]
  for a in B:
   r=[Q(dot(a,s),d)for s,d in zip(S,D)]
   e=[Q(u)-sum(z*v for z,v in zip(r,c))for u,c in zip(a,zip(*S))]if S else list(map(Q,a))
   S.append(e);D.append(dot(e,e));mu.append(r)
  return D,mu
 n=len(B);k=1
 D,mu=gs()
 while k<n:
  for j in range(k-1,-1,-1):
   r=round(mu[k][j])
   if r:
    B[k]=[u-r*v for u,v in zip(B[k],B[j])]
    D,mu=gs()
  if D[k]>=(Q(3,4)-mu[k][k-1]**2)*D[k-1]:
   k+=1
  else:
   B[k],B[k-1]=B[k-1],B[k]
   D,mu=gs();k=max(1,k-1)
 return B
def modular_rel(V,M):
 n=len(V);assert V[0]==1
 L=[[M]+[0]*(n-1)]
 for i in range(1,n):L.append([-V[i]%M]+[int(i==j)for j in range(1,n)])
 B=lll(L)
 for b in B:assert sum(x*y for x,y in zip(b,V))%M==0
 return sorted(B,key=lambda a:sum(x*x for x in a))
J=solver(q,X,stop=2)['free']
O={}
for t in range(-4,5):
 if t==0:continue
 F=J.copy();F[406]+=2*t
 R=solver(q,X,F,stop=128)
 if R['status']=='exact rational':
  print(t,'already rational',flush=True);continue
 if R['level']!=128:print(t,'obstruction',flush=True);continue
 M=R['modulus'];A=R['raw_lift']
 V={}
 for i in [2,3,4,5,13,51,55,61,65,66,78,94,105,106,111,117,118,121,125,135]:
  x=A[i]
  for d in (1,2,3,4):
   z=modular_rel([pow(x,j,M)for j in range(d+1)],M)[0]
   if z[-1] and max(map(abs,z))<=10**7:
    V[i]=z;break
 print(t,V,flush=True)
 O[t]=V
(p/'scout_F434_fourth_algebraic_relation.json').write_text(json.dumps(O,indent=2)+'\n')
