#!/usr/bin/env python3
"""Laurent valuation and low coefficients of the eight physical F507 strips."""
from pathlib import Path
src=Path('verify_D1244_DPS48_D887_infinite_checkerboard_limits.py').read_text()
exec(src[:src.index(chr(10)+'O=[]')])
from fractions import Fraction
case=int(sys.argv[1])if len(sys.argv)>1 else 0
d,c=Family[case],C[case];ix=c['coordinate_chart']
A=[make(a,int(d['u']),None)if a in d['diverging_vertices']else make(a,0,0)for a in range(3)]
Ext=np.array([[fac(A,h,a)for a in range(3)]for h in range(32)],object)
M4=set((4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3))
def co(i,j,k):
   return K.convert(int((i,j,k)in M4))-sum((u*v*w for u,v,w in zip(Ext[:,0,i],Ext[:,1,j],Ext[:,2,k])if u and v and w),zero)
T=np.array([co(*q)for q in product(*ix)],object).reshape(8,8,8)
assert min(ord0(f)for f in T.flat)>=0
Basis=[]
for a in range(2):
   fix=ix.copy();fix[a]=list(range(16))
   F=np.array([co(*q)for q in product(*fix)],object)
   F=np.moveaxis(F.reshape(tuple(map(len,fix))),a,0).reshape(16,64)
   F0=np.array([[lead(x,0)for x in r]for r in F[ix[a]]],object)
   J=list(mat(F0).rref()[1]);assert len(J)==8
   V=F[:,J]@np.array(mat(F[np.ix_(ix[a],J)]).inv().to_list(),object)
   print('support',a,'ready',flush=True)
   q=0 if a==0 else 2
   side=0 if a==0 else 1
   Qraw=[]
   for h,k in G[a]:
      X=A[q][side][N[32+h]:N[32+h+1]] # 2×4; column plane basis on A, row plane B.
      Q=mat(X).nullspace().to_list()
      K0=np.array([[sum((Q[p][i]*V[4*i+j if a==0 else 4*j+i,s]for i in range(4)),zero)for s in range(8)]
              for p,j in product(range(2),range(4))],object)
      H=np.array(mat(K0).nullspace().to_list(),object).T
      assert H.shape==(8,2)
      v,i,j=min((ord0(mat(H[[i,j]]).det()),i,j)for i,j in combinations(range(8),2));assert v<10**6
      H=H@np.array(mat(H[[i,j]]).inv().to_list(),object)
      assert min(ord0(f)for f in H.flat)>=0
      Qraw.append(H)
   Frame=np.concatenate(Qraw,axis=1);det=mat(Frame).det();assert det
   Inverse=np.array(mat(Frame).inv().to_list(),object)
   X=[Frame[:,2*j:2*j+2]@Inverse[2*j:2*j+2]for j in range(4)]
   print('frame pivot valuation',a,ord0(det),'projector min vals',[min(ord0(f)for f in Z.flat)for Z in X],flush=True)
   Basis.append(X)
O=[]
def J0(f,n):
    m=ord0(f)
    if m>n:return zero
    for j in range(m,n):f-=lead(f,j)*t0**j
    return lead(f,n)
for a,j in product(range(2),range(4)):
   V=Basis[a][j]
   W=sum(Basis[1-a][k]for k in range(4)if (j+k)%2==1-a)
   if a:V,W=W,V
   TT=np.stack([V@T[:,:,k]@W.T for k in range(8)],axis=2)
   val=min(ord0(f)for f in TT.flat)
   print('strip',a,j,'order',val,flush=True)
   Z=[[[[cast(J0(z,p))for z in r]for r in l]for l in TT]for p in range(val,1)]
   for p,L in enumerate(Z,val):
      X=np.array([[ [Rational(x)for x in r]for r in P]for P in L],object)
      r=[rmat(np.moveaxis(X,j,0).reshape(8,64)).rank()for j in range(3)]
      print('  coeff',p,r,flush=True)
   O.append(dict(a=a,j=j,order=val,jet_through0=Z))
for i,j,k in product(range(8),repeat=3):
   for p in range(min(z['order']for z in O),1):
      x=sum(Rational(z['jet_through0'][p-z['order']][i][j][k])for z in O if z['order']<=p)
      assert x==(Rational(cast(lead(T[i,j,k],0)))if p==0 else 0),(i,j,k,p)
q=Path(f'scout-D1245-DPS48-D887-infinite-strip-jets-case{case}.json');s=json.dumps(O,separators=(',',':'))+'\n';q.write_text(s);print(sha256(s.encode()).hexdigest())
