#!/usr/bin/env python3
"""High-precision rationalization of eight orbit-pair chart; prints exact only after replay."""
from itertools import product
from pathlib import Path
from fractions import Fraction
from hashlib import sha256
import sys,json
import numpy as np
from scipy.linalg import qr,solve
from flint import arb,arb_mat,ctx
P=Path('scout-D1227-DPS48-boundary-involution-blocks.json')
D=json.loads(P.read_text())
snapshot=int(sys.argv[1])if len(sys.argv)>1 else 0
den=int(sys.argv[2])if len(sys.argv)>2 else 32
dec=int(sys.argv[3])if len(sys.argv)>3 else 112
f=Path(f'scout-D1228-r16-group{snapshot}-seed0-cx0.npz')
X=np.load(f)
U=[X[f'arr_{a}'].copy()for a in range(3)]
fixed={}
for a in [1,2]:
 for j in range(8):
    h=int(np.argmax(np.abs(U[a][:,j])));v=U[a][h,j]
    U[a][:,j]/=v;U[0][:,j]*=v
    fixed[(a,h,j)]=1
T=[[[Fraction(t)*Fraction(1,2)for t in r]for r in p]for p in D['target']]
I=[x for x in product(range(8),repeat=3)if sum(y//4 for y in x)%2==0]
Eq=np.array([T[i][j][k]for i,j,k in I],float)
allid=list(product(range(3),range(8),range(8)))
ids=[x for x in allid if x not in fixed]
keya=np.array([x[0]for x in ids]);keyb=np.array([x[1]for x in ids]);keyc=np.array([x[2]for x in ids])
loc=np.array(I)
def fJ(U):
   r=(U[0][loc[:,0]]*U[1][loc[:,1]]*U[2][loc[:,2]]).sum(axis=1)-Eq
   Z=np.empty((256,176))
   for a in range(3):
      o=[j for j in range(3)if j!=a]
      m=keya==a;v=keyb[m];k=keyc[m]
      B=U[o[0]][loc[:,o[0]]];C=U[o[1]][loc[:,o[1]]]
      Z[:,m]=(loc[:,a,None]==v[None,:])*B[:,k]*C[:,k]
   return r,Z
raw,J=fJ(U)
_,M,C=qr(J,pivoting=True,mode='economic');out=171
assert np.min(np.abs(M.diagonal()[:out]))>1e-6 and np.max(np.abs(M.diagonal()[out:]))<1e-7
Q=sorted(map(int,C[:out]));free=sorted(map(int,C[out:]))
_,R,rows=qr(J[:,Q].T,pivoting=True,mode='economic');rows=list(map(int,rows[:out]))
pin={ids[w]:Fraction(float(U[ids[w][0]][ids[w][1:]])).limit_denominator(den)for w in free}
print('free',[(t,str(v),U[t[0]][t[1:]])for t,v in pin.items()],flush=True)
for t,v in pin.items():U[t[0]][t[1:]]=float(v)
for n in range(25):
   r,J=fJ(U)
   if n<9:print('low',n,np.linalg.norm(r),flush=True)
   if np.linalg.norm(r)<1e-13:break
   W=[np.zeros_like(u)for u in U]; c=solve(J[np.ix_(rows,Q)],-r[rows],assume_a='gen')
   for k,v in zip(Q,c):
      t=ids[k];W[t[0]][t[1:]]=v
   step=1.
   while step>1e-9:
      V=[x+step*y for x,y in zip(U,W)]
      if np.linalg.norm(fJ(V)[0])<np.linalg.norm(r):U=V;break
      step*=.5
   if step<=1e-9:break
if np.linalg.norm(fJ(U)[0])>1e-8:raise ValueError('incompatible rational pins / false numerical branch')
# Recompute the same square system in ball arithmetic, taking midpoints
# between iterations; this is reconstruction, not an interval existence proof.
ctx.dps=dec
def pn(x):return arb(x.numerator)/x.denominator
W=[[[arb(repr(float(z))).mid()for z in r]for r in u]for u in U]
for t,v in {**fixed,**pin}.items():W[t[0]][t[1]][t[2]]=pn(Fraction(v))
EQ=[pn(T[i][j][k])for i,j,k in I]
anchors=[ids[k]for k in Q]
def eval1(t):
    x,y,z=I[t]
    return sum(W[0][x][j]*W[1][y][j]*W[2][z][j]for j in range(8))-EQ[t]
def norm():
   V=[eval1(t)for t in range(256)]
   return max(float(abs(x))for x in V)
for m in range(16):
    print('high',m,norm(),flush=True)
    if norm()<10.0**(-min(dec-12,300)):break
    R=arb_mat([[-eval1(t)]for t in rows])
    A=arb_mat([[W[(a+1)%3][I[t][(a+1)%3]][j]*W[(a+2)%3][I[t][(a+2)%3]][j]if I[t][a]==b else arb(0)
                for a,b,j in anchors]for t in rows])
    Z=A.solve(R)
    for k,(a,b,j) in enumerate(anchors):W[a][b][j]=(W[a][b][j]+Z[k,0]).mid()
if norm()>1e-75:raise ValueError('other equation residual not explained')
vals=[[[v.mid().str(dec-7,radius=False)for v in r]for r in x]for x in W]
tag=f'D1229-boundary-r16-rationalize-{snapshot}-{den}'
p=Path(tag+'-hp.json')
p.write_text(json.dumps(dict(high_precision=vals,free=[(t,str(v))for t,v in pin.items()],gauge=[list(t)for t in fixed],rows=rows,chosen=anchors),indent=2)+'\n')
for bound in [2**16,2**24,2**32,2**48,2**64,2**96]:
    L=[[[Fraction(v).limit_denominator(bound)for v in row]for row in q]for q in vals]
    good=sum(sum(L[0][i][l]*L[1][j][l]*L[2][k][l]for l in range(8))==T[i][j][k]for i,j,k in I)
    print('rational reconstruction',bound,good,'of',len(I),flush=True)
    if good==len(I):
      q=Path(tag+'-EXACT-Q.json')
      s=json.dumps(dict(reps=[[[str(v)for v in row]for row in x]for x in L],source=sha256(P.read_bytes()).hexdigest(),
         all_256_even_coefficients=True,odd_coefficients_cancel_by_exact_involution=True),indent=2)+'\n'
      q.write_text(s);print('EXACT-Q',sha256(s.encode()).hexdigest(),flush=True);break
