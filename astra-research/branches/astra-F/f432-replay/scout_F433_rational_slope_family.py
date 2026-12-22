"""Scout a 3-variable rational/ring chart through F432, not a certificate until exact identity."""
from pathlib import Path
from itertools import product
from math import prod
from fractions import Fraction
from hashlib import sha256
import json
p=Path(__file__).parent
root=p.parent/'f428-replay'
qf=root/'scout_F428_rank17_padic_reconstruct.py'
# Reuse the exact Newton helpers, changing integer modular reduction to integral 2-adic rationals.
def q2mod(x,m):
 x=Fraction(x);assert x.denominator%2
 return x.numerator*pow(x.denominator,-1,m)%m

src=qf.read_text().split('rng=random.Random(428)')[0]
src=src.replace('assert all((u-v)%M==0 for u,v in zip(X,Z))','assert all(q2mod(u-v,M)==0 for u,v in zip(X,Z))')
src=src.replace('bit(((u-v)//M%2 for u,v in zip(X,Z)))','bit((q2mod(Fraction(u-v)/M,2) for u,v in zip(X,Z)))')
src=src.replace('assert all((u-v)%M==0 for u,v in zip(X,ra(unflatten(Y))))','assert all(q2mod(u-v,M)==0 for u,v in zip(X,ra(unflatten(Y))))')
H=globals().copy();H['__file__']=str(qf)
exec(compile(src,str(qf),'exec'),H)
D=p.parent.parent/'astra-D'/'verify-D956-DPS48-exterior-exceptional-divisor.json'
raw=D.read_bytes();assert sha256(raw).hexdigest()=='8b1eb952b655421c83ba79f5eb67e2a111d8a43edaade6c5b4f636ebf9011458'
D=json.loads(raw)
X=[d['slot_limits'] for d in D['axes']]
U=H['U'];R0=H['R0'];q=H['J']['binary_slot_factors'];solver=H['solve_system']
def poly(c,r):return sum(Fraction(v)*r**i for i,v in enumerate(c))
P=set((4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3))
Y=[]
def targets(t):
 return [[[poly(c,r)/poly(s['den'],r) for c in s['num']]for s in X[a]]for a,r in enumerate(t)]
grid=(1,-1,3)
for t in product(grid,repeat=3):
 W=targets(t)
 assert all(len(s)==16 and sum(s[5*j]for j in range(4))==1 and all(v.denominator%2 for v in s)for a in W for s in a)
 V={}
 for u,v,w in product(*U):
  i,l=divmod(u,4);k,n=divmod(v,4);m,j=divmod(w,4)
  V[u,v,w]=int((u,v,w)in P)-sum(W[0][q0][4*i+j]*W[1][q0][4*k+l]*W[2][q0][4*m+n]for q0 in range(32))
 C=[V[u,v,w]for u,v,w in product(*U)]
 assert all(q2mod(v,2)==R0[256*u+16*v0+w]%2 for (u,v0,w),v in V.items())
 K=solver(q,C,stop=64)
 print(t,{j:v for j,v in K.items()if j!='slots'},flush=True)
 O={'slopes':t,'result':K}
 if K['status']=='exact rational':
  R=[]
  for u,v,w in product(range(16),repeat=3):
   i,l=divmod(u,4);k,n=divmod(v,4);m,j=divmod(w,4)
   R.append(int((u,v,w)in P)-sum(W[0][q0][4*i+j]*W[1][q0][4*k+l]*W[2][q0][4*m+n]for q0 in range(32)))
  # Derive Tucker maps directly over Q with columns chosen independently mod2.
  def mapR(R):
   M=[]
   for a in range(3):
    C=[]
    for i,j in product(range(16),repeat=2):
     x=[0]*3;x[(a+1)%3]=i;x[(a+2)%3]=j
     s0=[]
     for g in range(16):
      x[a]=g;s0.append(R[256*x[0]+16*x[1]+x[2]])
     C.append(s0)
    J=H['piv'](sum(q2mod(s[k],2)<<j for j,k in enumerate(U[a]))for s in C)
    assert len(J)==8
    I=H['inv']([[C[j][i]for j in J]for i in U[a]])
    V=[[sum(C[j][i]*I[k][c] for k,j in enumerate(J)) for c in range(8)]for i in range(16)]
    assert [[sum(V[i][k]*s[U[a][k]]for k in range(8))for i in range(16)]for s in C]==C
    M.append(V)
   return M
  A=K['slots'];L=mapR(R)
  B0=[[[sum(g*x for g,x in zip(row,s[a]))for row in L[a]]for a in range(3)]for s in A]
  assert [sum(prod(s[a][t[a]]for a in range(3))for s in B0)for t in product(range(16),repeat=3)]==R
  O['ambient_slots']=B0
  O['max_num']=max(abs(v.numerator)for s in B0 for a in s for v in a)
  O['max_den']=max(v.denominator for s in B0 for a in s for v in a)
  print('verified',t,O['max_num'],O['max_den'],flush=True)
 Y.append(O)
(p/'scout_F433_rational_slope_family.json').write_text(json.dumps(Y,indent=2,default=str)+'\n')
