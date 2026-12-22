#!/usr/bin/env python3
"""Check exact F507 moving plane limits in D887's physical infinity lattice."""
from pathlib import Path
src=Path('scout_D1207_DPS48_D887_boundary_polar_groups.py').read_text()
exec(src[:src.index(chr(10)+'O=[]')])
from sympy import Matrix,Rational
from hashlib import sha256
import gzip
G=[[[0,10],[1,8],[4,13],[7,11]], [[2,6],[3,15],[5,9],[12,14]]]
Family=json.loads(gzip.decompress(Path('scout-D1199-DPS48-D887-compact-boundary-residuals.json.gz').read_bytes()))
C=json.loads(Path('scout-D1201-DPS48-boundary-residual-slice-algebra.json').read_text())
def lim(L):
 assert L.shape==(4,2)
 p,i,j=min((ord0(mat(L[[i,j]]).det()),i,j)for i,j in combinations(range(4),2))
 assert p<10**6
 M=L@np.array(mat(L[[i,j]]).inv().to_list(),object)
 assert min(ord0(x)for x in M.flat)>=0
 F=Matrix([[Rational(cast(lead(x,0)))for x in q]for q in M])
 assert F.rank()==2
 return F
def rmat(x):return Matrix([[Rational(e)for e in r]for r in x])
def save(z):return [[[str(e)for e in r]for r in x.tolist()]for x in z]
O=[]
for i,(d,c)in enumerate(zip(Family,C)):
   A=[make(a,int(d['u']),None)if a in d['diverging_vertices']else make(a,0,0)for a in range(3)]
   X=np.array([[[Rational(q)for q in r]for r in p]for p in d['residual']],object)
   idx=c['coordinate_chart']
   U=[]
   frames=[]
   for a in range(2):
      S=np.moveaxis(X,a,0).reshape(16,256)
      Mrow=Matrix(S[idx[a]].tolist());pp=list(Mrow.rref()[1]);assert len(pp)==8
      V=Matrix(S[:,pp].tolist())*Mrow[:,pp].inv()
      assert V*Mrow==Matrix(S.tolist())
      z=0 if a==0 else 2
      side=0 if a==0 else 1
      H=[]
      for h,k in G[a]:
         W=A[z][side][N[32+h]:N[32+h+1]].T
         Z=A[z][side][N[32+k]:N[32+k+1]].T
         assert mat(np.c_[W,Z]).rank()==2
         F=lim(W)
         Q=Matrix.hstack(*F.T.nullspace()).T
         Mker=Matrix([[sum(Q[p,r]*V[4*r+s if a==0 else 4*s+r,j]for r in range(4))for j in range(8)]
            for p,s in product(range(2),range(4))])
         H.append(Matrix.hstack(*Mker.nullspace()))
      frames.append(H)
      if [v.shape[1]for v in H]!=[2]*4:
         U.append(sum(v.shape[1]for v in H));continue
      U.append(Matrix.hstack(*H).rank())
   print(i,d['diverging_vertices'],d['u'],'dimensions/ranks',[[v.shape[1]for v in M]for M in frames],U,flush=True)
   dd=dict(vertices=d['diverging_vertices'],u=d['u'],flag_dimension=[[v.shape[1]for v in M]for M in frames],frame_rank=U,
      frames=[save(I)for I in frames])
   if U==[8,8] and all([x.shape[1]for x in H]==[2]*4 for H in frames):
      f0,f1=[Matrix.hstack(*H).inv()for H in frames]
      TT0=X[np.ix_(*idx)]
      TT=np.stack([np.array(f0*rmat(TT0[:,:,k])*f1.T,object)for k in range(8)],axis=2)
      strips=[]
      for a,j in product(range(2),range(4)):
         q=[2*k+s for k,s in product(range(4),range(2))if (k+j)%2==1-a]
         F=TT[2*j:2*j+2][:,q]if a==0 else TT[q][:,2*j:2*j+2].transpose(1,0,2)
         rk=[rmat(np.moveaxis(F,k,0).reshape(F.shape[k],-1)).rank()for k in range(3)]
         strips.append(rk)
      print('  strip ranks',strips,flush=True)
      dd['strip_ranks']=strips
   O.append(dd)
s=json.dumps(O,indent=2)+'\n';p=Path('verify-D1244-DPS48-D887-infinite-checkerboard-limits.json');p.write_text(s);print(sha256(s.encode()).hexdigest())
