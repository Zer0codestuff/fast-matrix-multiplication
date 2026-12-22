#!/usr/bin/env python3
"""The literal limiting exterior and residual at D887's v=infinity boundary."""
from pathlib import Path
src=Path('scout_D1195_DPS48_D887_canonical_gauge_pole.py').read_text()
exec(src[:src.index('for a in [0,2]:')].replace('u**i*v**j','(u**i if i else one)*(v**j if j else one)'))
from verify_D873_DPS48_full_tangent import mod
from fractions import Fraction
from itertools import product,combinations
import gzip
def boundary(a,U):
 global u,v
 u=K.convert(U);v=one/t0
 L,R0=source(a,'L_channels'),source(a,'R_channels')
 C=[]
 for i,j in product(range(32),repeat=2):
    x=sum((z*y for z,y in zip(R0[i],L[j])),zero)
    if x:C.append((i,j,ord0(x)))
 score=[0]*32
 for _ in range(32):
    n=0
    for i,j,z in C:
       if score[j]>score[i]+z:score[j]=score[i]+z;n+=1
    if not n:break
 else:raise ValueError(('negative cycle',a))
 L1=np.array([L[j]*t0**(-score[j])for j in range(32)],object).T
 R1=np.array([R0[j]*t0**score[j]for j in range(32)],object)
 h=list(mat(L1).rref()[1]);assert len(h)==4
 for i0 in range(256):
    B=L1[:,h];H=np.array(mat(B).inv().to_list(),object)
    E=H@L1
    q,i,j=min((ord0(E[i,j]),i,j)for i,j in product(range(4),range(32)))
    if q>=0:break
    h[i]=j;assert len(set(h))==4
 else:raise ValueError('lattice pivot overrun')
 Rg=R1@B
 assert min(ord0(f)for f in Rg.flat)>=0
 return [np.array([[Fraction(cast(lead(x,0)))for x in r]for r in p],object)for p in (E.T,Rg)]
def regular(a,U,V):
 global u,v
 u=K.convert(U);v=K.convert(V)
 return [np.array([[Fraction(cast(x))for x in r]for r in source(a,k)[:32]],object)for k in ('L_channels','R_channels')]
def mod0(v,p):return v.numerator*pow(v.denominator,-1,p)%p
def tensor(E):
    T=np.zeros((16,16,16),object)
    for X,Y,Z in E:T+=X[:,None,None]*Y[None,:,None]*Z[None,None,:]
    return T
D0=[]
H=np.zeros((16,16,16),object)
for i,j,k in product(range(4),repeat=3):H[4*i+j,4*j+k,4*k+i]=1
for shape in [(0,),(2,),(0,2)]:
 for u0 in [QQ(0),QQ(1),QQ(2),QQ(-2)]:
    A=[boundary(a,u0)if a in shape else regular(a,0,0)for a in range(3)]
    Y=[[(A[a][0][h][:,None]*A[(a+1)%3][1][h][None,:]).reshape(16)for a in range(3)]for h in range(32)]
    R=H-tensor(Y)
    p=251
    T=np.array([mod0(Fraction(t),p)for t in R.ravel()],np.int64).reshape(16,16,16)
    E=np.array([mod0(Fraction(t),p)for t in np.array(Y,object).ravel()],np.int64).reshape(32,3,16)
    rr=[mod(np.moveaxis(T,a,0).reshape(16,256),p).rank()for a in range(3)]
    er=[mod((E[:,a,:,None]*E[:,b,None,:]).reshape(32,256)%p,p).rank()for a,b in combinations(range(3),2)]
    support=int(np.count_nonzero(T));Z0=[]
    def cn(x):
      c=next(k for k in x if k)
      return tuple(q/c for q in x)
    for a,b in combinations(range(3),2):
      Q={}
      for h,(X,Y0,Z) in enumerate(Y):
        k=cn([X,Y0,Z][a])+cn([X,Y0,Z][b]);Q.setdefault(k,[]).append(h)
      Z0.append([l for l in Q.values()if len(l)>1])
    print(shape,u0,'residual',rr,support,'exterior pair',er,Z0,flush=True)
    D0.append(dict(diverging_vertices=shape,u=str(u0),residual_flat_rank_mod251=rr,exterior_pair_rank_mod251=er,
        exact_gray_collisions=Z0,residual=[[[str(x)for x in z]for z in y]for y in R]))
p=Path('scout-D1199-DPS48-D887-compact-boundary-residuals.json.gz')
s=json.dumps(D0,separators=(',',':'))+'\n';p.write_bytes(gzip.compress(s.encode(),mtime=0))
print(sha256(p.read_bytes()).hexdigest())
