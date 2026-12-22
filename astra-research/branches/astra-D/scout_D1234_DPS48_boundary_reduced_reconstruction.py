#!/usr/bin/env python3
"""Rational controls on 32-variable reduced coupled four-dyad system."""
from pathlib import Path
src=Path('scout_D1233_DPS48_boundary_reduced_pair_formula.py').read_text()
exec(src[:src.index("Z=jac(X)")])
from flint import arb,arb_mat,ctx
import sys
den=int(sys.argv[1])if len(sys.argv)>1 else 5
digits=int(sys.argv[2])if len(sys.argv)>2 else 240
chart=sys.argv[3]if len(sys.argv)>3 else 'auto'
r=28
J=jac(X)
_,s,V0=np.linalg.svd(J)
null=V0[r:]
candidates=[k for k in range(32)if k%16<12]
if chart=='a0':
 free=[0,1,2,3]
 assert abs(np.linalg.det(null[:,free]))>1e-10
elif chart=='rand':
 rng=np.random.default_rng(1234+den);sel=rng.choice(candidates,16,replace=False)
 _,_,O=qr(null[:,sel],pivoting=True,mode='economic');free=sorted([int(sel[q])for q in O[:4]])
else:
 _,_,O=qr(null[:,candidates],pivoting=True,mode='economic');free=sorted([candidates[q]for q in O[:4]])
active=sorted(set(range(32))-set(free))
_,_,rows=qr(J[:,active].T,pivoting=True,mode='economic');rows=list(map(int,rows[:r]))
ctrl={k:Fraction(float(X.flat[k])).limit_denominator(den)for k in free}
init={k:float(X.flat[k])for k in free}
print('four controls',[(k,str(v),init[k])for k,v in ctrl.items()],flush=True)
for tt in range(1,21):
 for k in free:X.flat[k]=((20-tt)*init[k]+tt*float(ctrl[k]))/20.
 for i in range(25):
    E=f(X).ravel()
    if np.linalg.norm(E)<1e-12:break
    Y=jac(X);z=solve(Y[np.ix_(rows,active)],-E[rows],assume_a='gen')
    Z=np.zeros(32);Z[active]=z;step=1.
    while step>1e-10:
       Y=X+step*Z.reshape(2,16)
       if np.linalg.norm(f(Y))<np.linalg.norm(E):X=Y;break
       step*=.5
    if step<=1e-10:break
 if np.linalg.norm(f(X))>1e-6:raise ValueError(('bad numeric continuation',tt,np.linalg.norm(f(X))))
 if tt%4==0:print('low',tt,np.linalg.norm(f(X)),flush=True)
ctx.dps=digits
fh=lambda x:arb(x.numerator)/x.denominator
Ctr=[arb_mat([[fh(Fraction(t))for t in rr]for rr in q])for s in D['cross_blocks'] for q in s]
E=[fh(Fraction(t))for mat in D['even_target']for row in mat for t in row]
W=[arb(repr(float(v))).mid()for v in X.flat]
for k,c in ctrl.items():W[k]=fh(c)
idx=list(product(range(4),repeat=3))
raw=[[ (i,j)for i,j in product(range(2),repeat=2)] for _ in range(3)]
def hk(W,needjac=True):
 R=E.copy()
 Z=[[arb(0)for _ in range(32)]for _ in range(64)]if needjac else None
 for g in range(2):
   K=[[[arb(1)if j==piv[g][a][h]else W[16*g+4*a+h]for h in range(4)]for j in range(2)]for a in range(3)]
   Phi=[];Q=[]
   for a in range(3):
      b,c=[i for i in range(3)if i!=a]
      Z0=arb_mat([[K[b][x][h]*K[c][y][h]for h in range(4)]for x,y in raw[a]])
      Z1=Z0.inv().transpose()
      Q.append(Z1)
      Phi.append(Ctr[2*a+g]*Z1)
   for l,ii in enumerate(idx):
      for h in range(4):
         x,y,z=[Phi[a][ii[a],h]for a in range(3)]
         R[l]-=W[16*g+12+h]*x*y*z
         if needjac:Z[l][16*g+12+h]=-(x*y*z)
   if not needjac:continue
   for b,h in product(range(3),range(4)):
      V=[]
      for a in range(3):
         if a==b:V.append(arb_mat(4,4));continue
         c,d=[i for i in range(3)if i!=a]
         X0=arb_mat([[((K[d][y][h] if x!=piv[g][b][h] else arb(0)) if c==b else
                      (K[c][x][h] if y!=piv[g][b][h] else arb(0)))if t==h else arb(0)
                      for x,y in raw[a]]for t in range(4)])
         V.append(-Phi[a]*X0*Q[a])
      for l,ii in enumerate(idx):
         s=arb(0)
         for a in range(3):
            if a==b:continue
            for j in range(4):
               o=[c for c in range(3)if c!=a]
               s+=V[a][ii[a],j]*Phi[o[0]][ii[o[0]],j]*Phi[o[1]][ii[o[1]],j]*W[16*g+12+j]
         Z[l][16*g+4*b+h]=-s
 return R,Z
for it in range(14):
 z,J=hk(W)
 err=max(float(abs(x))for x in z)
 print('high',it,err,flush=True)
 if err<10.0**(-min(digits-12,300)):break
 A=arb_mat([[J[i][k]for k in active]for i in rows])
 C0=A.solve(arb_mat([[-z[i]]for i in rows]))
 for i,k in enumerate(active):W[k]=(W[k]+C0[i,0]).mid()
assert max(float(abs(x))for x in hk(W,False)[0])<1e-85
v=[x.mid().str(digits-7,radius=False)for x in W]
tag=f'D1234-boundary-r16-reduced-{chart}-{den}'
p=Path(tag+'-hp.json')
p.write_text(json.dumps(dict(high_precision=v,controls={str(k):str(x)for k,x in ctrl.items()},pivots=piv),indent=2)+'\n')
from flint import fmpq as Qs,fmpq_mat as Qm
def qm(x):return Qs(x.numerator,x.denominator)
def exact_test(X):
 R=[qm(Fraction(t))for m in D['even_target']for row in m for t in row]
 for g in range(2):
    K=[[[Qs(1)if j==piv[g][a][h]else X[16*g+4*a+h]for h in range(4)]for j in range(2)]for a in range(3)]
    p=[]
    for a in range(3):
       b,c=[i for i in range(3)if i!=a]
       Z=Qm([[K[b][i][h]*K[c][j][h]for h in range(4)]for i,j in product(range(2),repeat=2)])
       try:P=Z.inv().transpose()
       except ZeroDivisionError:return 0
       p.append(Qm([[qm(Fraction(t))for t in row]for row in D['cross_blocks'][a][g]])*P)
    for k,i in enumerate(idx):
       R[k]-=sum(p[0][i[0],j]*p[1][i[1],j]*p[2][i[2],j]*X[16*g+12+j]for j in range(4))
 return sum(z==0 for z in R)
for k in [12,16,22,32,48,64,96,140]:
 U=[qm(Fraction(t).limit_denominator(2**k))for t in v]
 n=exact_test(U);print('rational reconstruction',k,n,'of64',flush=True)
 if n==64:
   p=Path(tag+'-EXACT-Q-PLUS.json');s=json.dumps(dict(solution=list(map(str,U)),pivots=piv,even_target_exact=True,
       half_product_weights_require_square_check=True),indent=2)+'\n';p.write_text(s);print(sha256(s.encode()).hexdigest());break
