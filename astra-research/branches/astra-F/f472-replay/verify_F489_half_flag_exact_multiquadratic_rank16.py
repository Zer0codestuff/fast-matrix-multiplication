"""Reconstruct in the exact compositum and check all native Brent identities."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import gcd,isqrt,prod
from collections import Counter
import json
from flint import fmpz
p=Path(__file__).parent
P=p/'scout_F474_rank16_native_ranktwo_augmented.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nfor t0')[0],str(P),'exec'),H)
p0=H['p0'];D0=H['H']
P=p/'scout_F473_odd_prime_algebraic_core_shapes.py'
raw=P.read_text();i=raw.index('def short');j=raw.index('Y=[]',i)
D=globals().copy();exec('from math import gcd,lcm\nfrom fractions import Fraction as Q\nfrom flint import fmpz_mat, fmpz_poly\n'+raw[i:j],D)
F=p/f'scout_F484_middle_same_colour_flag_hensel_p{p0}_d125.json'
raw0=F.read_bytes();K=json.loads(raw0)
def sf(a):
 if not a:return 0,0
 B=fmpz(abs(a));Z=list(B.factor())
 u=prod(int(p)**(k//2)for p,k in Z)
 return a//(u*u),u
C=[]
for e in K:
 Z=e['result'];X=list(map(int,Z['raw']));N=int(Z['modulus'])
 A=[D['rel'](x,N,dmax=4,bits=40)for x in X]
 assert all(z and len(z) in (2,3)for z in A)
 V={1:1};U=[]
 for x,z in zip(X,A):
  if len(z)==2:
   U.append((1,0,0,z));continue
  d,b,c=z
  w,m=sf(b*b-4*d*c);assert w not in (0,1)
  q=2*c*x+b;g=gcd(m,N);n=N//g
  assert q%g==0
  r=q//g*pow(m//g,-1,n)%n
  assert r*r%n==w%n
  if w not in V:V[w]=r
  assert r%n==V[w]%n or r%n==(-V[w])%n
  sig=1 if r%n==V[w]%n else -1
  U.append((w,m,sig,z))
 print('square classes',Counter(a for a,_,_,_ in U),flush=True)
 class F:
  def __init__(s,x):
   s.x={i:Q(v)for i,v in (x if isinstance(x,dict)else {1:x}).items()if v}
  def __add__(a,b):
   if not isinstance(b,F):b=F(b)
   w=dict(a.x)
   for i,z in b.x.items():w[i]=w.get(i,Q(0))+z
   return F(w)
  __radd__=__add__
  def __neg__(a):return F({i:-x for i,x in a.x.items()})
  def __sub__(a,b):return a+-F(b) if not isinstance(b,F)else a+-b
  def __mul__(a,b):
   if not isinstance(b,F):b=F(b)
   w={}
   for i,v in a.x.items():
    for j,z in b.x.items():
     h=gcd(abs(i),abs(j));d=i*j//h**2
     w[d]=w.get(d,Q(0))+v*z*h*(-1 if i<0 and j<0 else 1)
   return F(w)
  __rmul__=__mul__
  def __bool__(a):return bool(a.x)
  def __eq__(a,b):
   if not isinstance(b,F):b=F(b)
   return a.x==b.x
  def out(a):return {str(i):str(v)for i,v in sorted(a.x.items())}
 W=[]
 for d,b,s,z in U:
  if len(z)==2:W.append(F(Q(-z[0],z[1])))
  else:W.append(F({1:Q(-z[1],2*z[2]),d:Q(s*b,2*z[2])}))
 t=[Q(-1)]*6;t[e['axis']]=Q(-1+2*p0)
 R=H['target'](t,H['IX']);L,_=H['maps'](t,R)
 Y=H['native'](W,L)
 B0=H['X']
 for a,i in product(range(2),range(16)):
  J0={0,1,4,7,8,10,11,13}
  if int((i in J0)^(a==0))!=e['group']:continue
  X0=B0[i][a];X1=Y[i][a]
  X0=[X0[j:j+4]for j in range(0,16,4)];X1=[X1[j:j+4]for j in range(0,16,4)]
  if a==0:X0=list(map(list,zip(*X0)));X1=list(map(list,zip(*X1)))
  # The fixed side is a two-space, so any two basis rows appended to any new row have rank <=2.
  from itertools import combinations
  for r in X1:
   for j,k in combinations(range(4),2):
    for c in combinations(range(4),3):
     Hm=[X0[j],X0[k],r]
     z=sum((-1)**sum(s[i]>s[j]for i,j in combinations(range(3),2))*prod(Hm[i][c[s[i]]]for i in range(3))for s in __import__('itertools').permutations(range(3)))
     assert not z
 assert not any(H['minors'](Y))
 checks=0
 for (i,j,k),r in zip(H['IX'],R):
  s=sum(a[i]*b[j]*c[k]for a,b,c in Y)
  assert s==r,((i,j,k),s.out(),r)
  checks+=1
 for b in Y:
  assert all(any(v)for v in b)
 print('exact',checks,flush=True)
 C.append(dict(t=list(map(str,t)),group=e['group'],signed_squarefree_generators=sorted(V),exact_Brent_checks=checks,
   native_slots=[[[w.out() if isinstance(w,F)else F(w).out()for w in a]for a in s]for s in Y]))
out=p/'verify_F489_half_flag_exact_multiquadratic_rank16.json'
out.write_text(json.dumps(dict(Hensel_source_sha256=sha256(raw0).hexdigest(),witnesses=C),indent=2)+'\n')
print(sha256(out.read_bytes()).hexdigest())
