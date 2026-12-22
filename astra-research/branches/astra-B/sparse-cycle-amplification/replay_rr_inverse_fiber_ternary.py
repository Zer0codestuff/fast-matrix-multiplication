"""Odd extension degree, nonconstant inverse witnesses, physical signed tape."""
from random import Random
from itertools import product
from pathlib import Path
import math,json
HERE=Path(__file__).parent
P=3;m=13;Q=P**m
Z=(0,)*m;ONE=(1,)+(0,)*(m-1);X=(0,1)+(0,)*(m-2)
def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b,strict=True))
def sc(k,a):return tuple(k*x%3 for x in a)
def sub(a,b):return add(a,sc(2,b))
def polmul(a,b):
 z=[0]*(len(a)+len(b)-1)
 for i,u in enumerate(a):
  if u:
   for j,v in enumerate(b):
    if v:z[i+j]=(z[i+j]+u*v)%3
 return z
def trim(z):
 while z and not z[-1]:z.pop()
 return z
def rem(a,F):
 a=list(a);d=len(F)-1
 for j in range(len(a)-1,d-1,-1):
  u=a[j]*F[-1]%3
  if u:
   for i,x in enumerate(F):
    if x:a[j-d+i]=(a[j-d+i]-u*x)%3
 return tuple((a+[0]*d)[:d])
def gdeg(a,b):
 a,b=trim(list(a)),trim(list(b))
 while b:a,b=b,trim(list(rem(a,b)))
 return len(a)-1
def mul(a,b,F):return rem(polmul(a,b),F)
def pw(a,n,F):
 z=(1,)+(0,)*(len(F)-2)
 while n:
  if n&1:z=mul(z,a,F)
  n>>=1;a=mul(a,a,F)
 return z
def irr(F):
 d=len(F)-1
 if not F[0]:return False
 x=(0,1)+(0,)*(d-2)
 if d==2:return all(sum(c*t**i for i,c in enumerate(F))%3 for t in range(3))
 assert d in (11,13,5)
 return pw(x,3**d,F)==x and gdeg(F,sub(pw(x,3,F),x))==0
rng=Random(8362)
F=next(f for f in (tuple(rng.randrange(3)for _ in range(m))+(1,)for _ in iter(int,1))if irr(f))
Rplus,Rminus=[f for f in ((a,b,1)for a,b in product(range(3),repeat=2))if irr(f)][:2]
assert Rplus!=Rminus
H=tuple(polmul(Rplus,Rminus));assert len(H)==5
mu=lambda a,b:mul(a,b,F)
power=lambda a,h:pw(a,h,F)
pi=lambda a:(rem(a,Rplus),rem(a,Rminus))
padd=lambda a,b:(add(a[0],b[0]),add(a[1],b[1]))
psub=lambda a,b:(sub(a[0],b[0]),sub(a[1],b[1]))
Cr={pi((a,b,c,d)): (a,b,c,d)for a,b,c,d in product(range(3),repeat=4)}
assert len(Cr)==81
def randf():return tuple(rng.randrange(3)for _ in range(m))
def randker():
 q=tuple(rng.randrange(3)for _ in range(m-4));v=tuple(polmul(q,H))
 assert len(v)==m and pi(v)==((0,0),(0,0))
 return v
G=[]
for _ in range(35000):
 s=tuple(rng.randrange(3)for _ in range(m-3))+(0,)*3
 if s==Z:continue
 r=power(s,Q-2)
 if any(r[m-3:])or pi(s)!=pi(r):continue
 assert mu(s,r)==ONE
 v=pi(s);t=(sc(2,v[0]),v[1])
 if all(k[2]!=t for k in G):G.append((s,r,t))
 if len(G)>=5:break
assert any(any(s[1:]) for s,_,_ in G)
# One-dimensional Riemann-Roch lift of scalar repeated +/- role symbols.
V=[(i,)+(0,)*(m-1)for i in range(3)]
bank={};seen=set();crosschecks=0;products=0;dataA={};dataB={}
def za(*vs):return tuple(sum(s)for s in zip(*vs))
def zs(c,a):return tuple(c*x for x in a)
def zm(a,b):return tuple(sum(a[(i//2)*2+k]*b[i%2+k*2]for k in range(2))for i in range(4))
def randm():return tuple(rng.randrange(-4,5)for _ in range(4))
assert zm((0,1,0,0),(0,0,1,0))!=zm((0,0,1,0),(0,1,0,0))
for s,r,t in G:
 slopes_to_x=mu(r,r)
 for lam in V:
  assert pi(mu(s,lam))==pi(mu(r,lam))
  if lam!=Z:assert (0,0) in padd(t,pi(mu(r,lam)))
 for j in range(16):
  a0=randf();x0=add(Cr[padd(t,pi(a0))]+(0,)*(m-4),randker())
  nu=sub(x0,mu(slopes_to_x,a0))
  assert psub(pi(x0),pi(a0))==t
  beta=randf();rows=[];cols=[]
  for lam in V:
   a=add(a0,mu(s,lam));x=add(x0,mu(r,lam))
   assert x==add(mu(slopes_to_x,a),nu) and psub(pi(x),pi(a))==t
   b=sub(sub(beta,mu(nu,a)),sc(2,mu(slopes_to_x,mu(a,a))))
   y=add(mu(a,x),b)
   assert ((a,b),(x,y)) not in seen;seen.add(((a,b),(x,y)))
   rows.append((a,b));cols.append((x,y))
  for i,j in product(range(3),repeat=2):
   if i==j:continue
   a,b=rows[i];x,y=cols[j]
   lam=sub(V[j],V[i]);v=psub(pi(x),pi(a))
   assert v==padd(t,pi(mu(r,lam))) and (0,0) in v
   assert sub(sub(y,mu(a,x)),b)==sc(2,mu(lam,lam));crosschecks+=1
  for x in rows:
   if x not in dataA:dataA[x]=randm(),randm()
  for y in cols:
   if y not in dataB:dataB[y]=randm(),randm()
  A,B=[[DATA[p]for p in indices]for DATA,indices in [(dataA,rows),(dataB,cols)]]
  AA=za(*(p[0]for p in A));BB=za(*(p[0]for p in B));P0=zm(AA,BB);products+=1
  for i in range(3):
   P_i=zm(za(AA,zs(-1,A[i][0]),A[i][1]),
           za(BB,zs(-1,B[i][0]),zs(-1,B[i][1])));products+=1
   corr=[]
   for j in range(3):
    if j==i:continue
    for desc,k,ell in ((0,i,j),(1,j,i)):
     raw=(za(A[k][0],zs(-1,A[k][1])),B[ell][0]) if desc==0 else (A[k][0],za(*B[ell]))
     key=(desc,rows[k],cols[ell])
     if key in bank:assert bank[key][0]==raw
     else:bank[key]=raw,zm(*raw)
     corr.append(bank[key][1])
   z=za(P0,zs(-1,P_i),*(zs(-1,r)for r in corr))
   assert z==za(zm(A[i][0],B[i][0]),zm(A[i][1],B[i][1]))
report=dict(extension_degree=m,Q=Q,place_polynomial=F,role_polynomials=[Rplus,Rminus],fixed_actual_types=len(G),
            nonconstant_inverse_witnesses=sum(any(a[1:])for a,_,_ in G),
            evaluated_inverse_and_type_affine_identities=len(G)*len(V),physical_cross_tests=crosschecks,
            exact_ordered_M2Z_outputs=len(seen),private_products=products,bank_keys=len(bank))
print(report)
(HERE/'RR-INVERSE-FIBER-ALL-TERNARY-AFFINE-MASK-REPLAY.json').write_text(json.dumps(report,indent=2)+'\n')
