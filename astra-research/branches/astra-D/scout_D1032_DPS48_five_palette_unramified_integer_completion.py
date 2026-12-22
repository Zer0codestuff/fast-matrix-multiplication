#!/usr/bin/env python3
"""Try 2-integral representatives of the exact fixed-U tape over Q(zeta3)."""
from pathlib import Path
from itertools import product
from sympy import QQ,Matrix,zeros,eye,Symbol,Rational,ImmutableMatrix
from sympy.polys.matrices import DomainMatrix
from flint import fmpq
import numpy as np,json
from verify_D948_DPS48_explicit_palette_torus import model
from verify_D873_DPS48_full_tangent import raw
from verify_D934_DPS48_six_palette_residual_support import make_poly
from functools import lru_cache

def main():
 Q=QQ.alg_field_from_poly(__import__('sympy').Poly(Symbol('w')**2+Symbol('w')+1))
 w=Q.unit; T,ds,_=raw();T=T.reshape(48,3,4,4).astype(np.int64)
 J0='verify-D881-DPS48-fixed-U-rational-surface.json'
 Y,order=make_poly(J0);j=json.loads(Path(J0).read_bytes());assert order==[1,2,0]
 den=j['denominator'];mod=model()
 def C0(A,x,y):return sum((Q.from_sympy(Rational(str(q)))*x**int(i)*y**int(j) for (i,j),q in A.to_dict().items()),Q.zero)
 def cm(A,x,y):return np.array([C0(q,x,y)for q in A.flat],object).reshape(A.shape)
 def setm(A):return np.array([Q.convert(int(v))for v in A.flat],object).reshape(A.shape)
 def inv(A):
    U=DomainMatrix(A.tolist(),A.shape,Q).inv()
    return np.array(U.to_list(),object)
 def canon(t,u,a):
    W=mod[a][-1];V=[]
    for f,g,d in W:
       inv0=Q.one/C0(d,t,u)
       v=np.array([C0(q,t,u)for q in f],object);z=np.array([C0(q,t,u)for q in g],object)
       V.append(np.outer(v,z)*inv0)
    return V
 def exceptional(x,a):
   c,tr,sg,*_=mod[a]
   e=setm(np.array([int(h==c[0])*sg[h]for h in range(4)],np.int64));l=setm(np.array(sg,np.int64))
   t=x-Q.one;G=setm(np.eye(4,dtype=np.int64))*t+np.outer(e,l)*(Q.one-t)
   return inv(G).T if tr else G
 def align(A,B):
    R=[];I=setm(np.eye(4,dtype=np.int64))
    for a,b in zip(A,B):
       G=np.stack([(E@a-b@E).reshape(-1)for E in setm(np.eye(16,dtype=np.int64)).reshape(16,4,4)],axis=1)
       R.extend(G.tolist())
    N=DomainMatrix(R,(len(R),16),Q).nullspace()
    assert N.shape==(1,16),N.shape
    L=np.array(N.to_list(),object).reshape(4,4)
    d=next(x for x in L.flat if x)
    return L/d
 def val(f):
    def v2(n):
       n=abs(int(n));return (n&-n).bit_length()-1 if n else 10**6
    return min((v2(t.numerator)-v2(t.denominator)for t in f.to_list()),default=10**6)
 def sf(x):return str(Q.to_sympy(x))
 J=json.loads(Path('verify-D887-DPS48-five-parameter-splice.json').read_text())
 starts=np.cumsum([0]+J['channels_per_slot'])
 def tape(P,x,y,a,den):
    K=np.full((64,4),Q.zero,dtype=object)
    for (i,j),L in P:
       U=x**i*y**j/den
       for k,q in L:K.flat[k]+=U*Q.convert(q)
    return K
 opts0=[w,-w,w*w,-w*w,Q.convert(-1),Q.convert(3)]
 opts=[list(product(opts0,repeat=2)),[(x,Q.one/x)for x in opts0],list(product(opts0,repeat=2))]
 T0=[]
 for a,Z in enumerate(J['local_vertex_tapes']):
    V=[]
    for x,y in opts[a]:
       if val(x-Q.one)!=val(y-Q.one):continue
       if a==0:
          b=(y+Q.one)/(y-Q.one);A=-(b+Q.one)/x-Q.one
          u=(A+b)/Q.convert(2);v=(A-b)/Q.convert(4)
       elif a==1:
          u=-Q.one-x;v=Q.zero
       else:
          b=(y+Q.one)/(y-Q.one);u=y*(Q.one-x)/(y-Q.one)-Q.one;v=(u-b)/Q.convert(2)
       d=sum((Q.convert(c)*u**i*v**j for (i,j),c in J['denominators'][a]),Q.zero)*Q.convert(Z['scale'])
       if not d:continue
       A,D=[tape(Z[k],u,v,a,d)for k in ('L_channels','R_channels')]
       PA=[np.outer(A[i],D[i])for i in range(32)]
       PA=[M/sum(np.diag(M))for M in PA]
       H=exceptional(x,a)@align(PA,canon(x,y,a))
       b=H@A.T;e=D@inv(H)
       V.append((x,y,b.T,e));print('vertex',a,sf(x),sf(y),flush=True)
    T0.append(V)
 D0=[]
 for a in range(3):
    b=(a+1)%3
    N={}
    for i,(_,_,U,_) in enumerate(T0[a]):
      for j,(_,_,_,V) in enumerate(T0[b]):
       H=[U[starts[h]:starts[h+1]].T@V[starts[h]:starts[h+1]]for h in range(48)]
       N[i,j]=(H,np.array([min(val(q)for q in L.flat)for L in H],np.int64))
    D0.append(N)
 O=[];best=-1000
 for i,j,k in product(*(range(len(q))for q in T0)):
    co=[D0[0][i,j],D0[1][j,k],D0[2][k,i]]
    vv=sum(z[1]for z in co);assert vv[:32].min()>=0
    rt=int(vv.min());bad=int(np.sum(vv<0))
    if rt>best or rt>=0:
       best=max(rt,best)
       q=dict(palettes=[list(map(sf,T0[a][n][:2]))for a,n in enumerate((i,j,k))],min_valuation=rt,bad_slots=bad,all_valuations=vv.tolist())
       O.append(q);print('improved',q,flush=True)
       if rt>=0:q['gauged_factors']=[[[list(map(str,f.to_list()))for f in G[0][i].flat]for G in co]for i in range(48)]
 Path('scout-D1032-DPS48-five-palette-Qzeta3-integral-lift.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
