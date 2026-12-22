"""Fixed F428 chart Newton lifts over Z2; definite rational solutions only after exact replay."""
from pathlib import Path
from itertools import product
from math import gcd,isqrt
from fractions import Fraction as Q
import json,re,random,sys
# Import portable helpers and exactly pinned targets without depending on generated NumPy state.
shared=Path(__file__).parent/'scout_F428_rank17_Mod4_lifts.py'
exec(compile(shared.read_text().split('q=J[\'binary_slot_factors\']')[0],str(shared),'exec'))
def flatten(F):return [z for s in F for a in s for z in a]
def unflatten(Y):return [[list(Y[24*i+8*a:24*i+8*a+8])for a in range(3)]for i in range(len(Y)//24)]
def ra(S):
 a=[0]*512
 for v in S:
  for i,j,k in product(range(8),repeat=3):
   a[64*i+8*j+k]+=v[0][i]*v[1][j]*v[2][k]
 return a

def rrat(x,m,lim):
 x%=m
 if x>m//2 and m-x<=lim:return Q(x-m)
 if x<=lim:return Q(x)
 a,b=m,x;c,d=0,1
 while abs(b)>lim:
  q=a//b;a,b=b,a-q*b;c,d=d,c-q*d
 if not d or abs(d)>lim or gcd(abs(b),abs(d))!=1 or (b-x*d)%m:return None
 return Q(b,d)

def solve_system(terms,X,fixed_free=None,stop=48):
 Q0=terms;Y=flatten([[[u>>j&1 for j in range(8)]for u in s]for s in terms])
 prim=set(24*i+8*a+(terms[i][a]&-terms[i][a]).bit_length()-1 for i in range(len(terms))for a in (0,1))
 J0=jac(terms)
 C={};free=[]
 for j,c in enumerate(J0):
  if j in prim:continue
  s=1<<j
  while c:
   k=c.bit_length()-1
   if k in C:
    d,t=C[k];c^=d;s^=t
   else:C[k]=(c,s);break
  if not c:free.append(j)
 F0={u:Y[u]for u in free}
 if fixed_free is None:fixed_free=F0
 assert set(fixed_free)==set(F0) and all(fixed_free[j]%2==Y[j]for j in free)
 M=2;n=1
 while n<stop:
  Z=ra(unflatten(Y))
  assert all((u-v)%M==0 for u,v in zip(X,Z))
  rhs=bit(((u-v)//M%2 for u,v in zip(X,Z)))
  s=0
  for j in free:
   if ((fixed_free[j]-Y[j])//M)%2:
    rhs^=J0[j];s|=1<<j
  while rhs:
   k=rhs.bit_length()-1
   if k not in C:return dict(status='obstruction',level=n+1,rank=len(C),free=F0,forced=fixed_free)
   v,t=C[k];rhs^=v;s^=t
  for j in range(len(Y)):Y[j]+=M*((s>>j)&1)
  n+=1;M*=2
  if n>=8 and n%4==0:
   a=[rrat(x,M,isqrt(M//2))for x in Y]
   if all(x is not None for x in a):
    W=unflatten(a)
    if ra(W)==X:
     return dict(status='exact rational',level=n,rank=len(C),free=F0,forced=fixed_free,slots=W)
  if not n%8: assert all((u-v)%M==0 for u,v in zip(X,ra(unflatten(Y))))
 return dict(status='continued to depth without exact rational reconstruction',level=n,rank=len(C),free=F0,forced=fixed_free)
rng=random.Random(428)
q=J['binary_slot_factors']
out=[]
for k,X in enumerate([C0,C1]):
 H=solve_system(q,X)
 print(k,{j:v for j,v in H.items()if j!='slots'},flush=True)
 if H['status']!='exact rational' and H['level']<13:
  for j in range(512):
   f={x:d+2*(rng.randrange(-2,3))for x,d in H['free'].items()}
   S=solve_system(q,X,f)
   if S['level']>H['level']:
    H=S
    print(k,{j:v for j,v in H.items()if j!='slots'},flush=True)
   if H['status']=='exact rational':break
 if H['status']=='exact rational':
  A=H['slots'];print(k,'full rational atom factors denominators',len(set(w.denominator for s in A for leg in s for w in leg)),'max',max(w.denominator for s in A for leg in s for w in leg), flush=True)
  M=maps(R if k==0 else R0)
  if M:
   W=[[[sum(Q(g)*x for g,x in zip(row,s[a]))for row in M[a]]for a in range(3)]for s in A]
   assert [sum(prod(s[a][t[a]]for a in range(3))for s in W)for t in product(range(16),repeat=3)]==(R if k==0 else R0)
   H['ambient_slots']=W
   I=[all(prod(u).denominator==1 for u in product(*s))for s in W]
   print(k,'physical whole atoms integral',sum(I),'/17',flush=True)
   H['ambient_whole_atom_integral']=I
 out.append(H)
(p/'scout_F428_rank17_padic_reconstruct.json').write_text(json.dumps(out,indent=2,default=str)+'\n')
