#!/usr/bin/env python3
"""Principal polar packet matroid and coefficient tensor at compactified D887 boundary."""
from pathlib import Path
src=Path('scout_D1198_DPS48_D887_canonical_infinity.py').read_text()
exec(src[:src.index('O=[]')].replace("QQ(sys.argv[1])if len(sys.argv)>1 else QQ(0)","QQ(0)"))
from fractions import Fraction
from itertools import combinations
from verify_D873_DPS48_full_tangent import mod
def make(a,U,V):
   global u,v
   u=K.convert(U);v=1/t0 if V is None else K.convert(V)
   L0,R0=source(a,'L_channels'),source(a,'R_channels')
   if V is not None:return L0,R0
   X=[[sum((a*b for a,b in zip(R0[i],L0[j])),zero)for j in range(32)]for i in range(32)]
   C=[(i,j,ord0(X[i][j])) for i,j in product(range(32),repeat=2)if X[i][j]]
   s=[0]*32
   for _ in range(32):
      n=0
      for i,j,z in C:
          if s[j]>s[i]+z:s[j]=s[i]+z;n+=1
      if not n:break
   else:raise ValueError(('negative cycle',a))
   L=np.array([L0[j]*t0**(-s[j])for j in range(32)],object).T
   B=L[:,:4];H=np.array(mat(B).inv().to_list(),object)
   return (H@L0.T).T,R0@B
def fac(A,h,a):return (A[a][0][N[h]:N[h+1]].T@A[(a+1)%3][1][N[h]:N[h+1]]).reshape(16)
def sv(q,p):
   q=Fraction(cast(q));return q.numerator*pow(q.denominator,-1,p)%p
def normal(v):
    x=next(z for z in v if z);return tuple(z/x for z in v)
def groups(L):
    D={}
    for i,k in enumerate(L,32):D.setdefault(tuple(k),[]).append(i)
    return list(D.values())
def wmat(A):
    return mat(A)
O=[]
for S in [(0,),(2,),(0,2)]:
 for u0 in [0,1,2,-2]:
   A=[make(a,u0,None)if a in S else make(a,0,0)for a in range(3)]
   L=np.array([[fac(A,h,a)for a in range(3)]for h in range(32,48)],object)
   Q=np.array([[min(ord0(q)for q in row)for row in rr]for rr in L])
   E=np.array([[[lead(v,int(k))for v in m]for m,k in zip(n,r)]for n,r in zip(L,Q)],object)
   F=np.array([[normal(r)for r in p]for p in E],object)
   assert max(Q.sum(axis=1))==min(Q.sum(axis=1))==-len(S)
   s=np.zeros((16,16,16),object);s.fill(zero)
   for X,Y,Z in E:s+=X[:,None,None]*Y[None,:,None]*Z[None,None,:]
   assert not any(s.flat)
   vals=[];gm=[]
   for a in range(3):
     gs=groups(F[:,a]);fs=mat(E[:,a]).rank()
     b,c=[i for i in range(3)if i!=a]
     A1=(E[:,b,:,None]*E[:,c,None,:]).reshape(16,256)
     Aa=wmat(A1);n=Aa.rank();gn=Aa.transpose().nullspace().to_list()
     fails=groups(np.concatenate((F[:,b],F[:,c]),axis=1))
     vals.append((fs,n,gs,fails));gm.append([[cast(q0)for q0 in v]for v in gn])
   K0=np.array([[sv(q0,251)for q0 in m]for m in E.reshape(16,-1)],np.int64).reshape(16,3,16)
   rows=(K0[:,0,:,None,None]*K0[:,1,None,:,None]*K0[:,2,None,None,:]).reshape(16,4096)%251
   Ks=mod(rows.T,251);T,tr=Ks.rref()
   bases=[next(j for j in range(16)if T[i,j])for i in range(tr)]
   Nk=[[int(T[i,j])for j in range(16)]for i in range(tr)]
   print(S,u0,'polar full rank',tr, 'factors/dyads',[(j[0],j[1],list(map(len,j[2])),list(map(len,j[3]))) for j in vals],flush=True)
   O.append(dict(S=S,u=u0,unscaled_pole_order=[list(map(int,k))for k in Q],factor_mode_ranks_groups=vals,
              opposite_dyad_null_rational=gm,principal_rank_mod251=tr,principal_rref_basis=bases,principal_rref251=Nk,
              principal_16_factors_exact=[[[cast(x)for x in r]for r in v]for v in E]))
out=Path('scout-D1207-DPS48-D887-boundary-polar-groups.json');s=json.dumps(O,separators=(',',':'))+'\n';out.write_text(s);print(sha256(s.encode()).hexdigest())
