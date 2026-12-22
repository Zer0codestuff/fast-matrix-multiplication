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
 Q=QQ.alg_field_from_poly(__import__('sympy').Poly(Symbol('w')**2-Symbol('w')+1))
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
 opts=[[(w,Q.one/w)],[(Q.one/w,w)],[(w,Q.one/w)]]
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
 from math import lcm,gcd
 Tm=np.array([[0,-1],[1,1]],object)
 def amat(q):
     v=[Rational(str(x))for x in q.to_list()]
     if not v:return np.zeros((2,2),object)
     if len(v)==1:return v[0]*np.eye(2,dtype=object)
     return Tm*v[0]+np.eye(2,dtype=object)*v[1]
 # G0*U*G1^-1; tensor product with left and right regular action on every block.
 F=[]
 for a in range(3):
    b=(a+1)%3
    L=np.stack([amat(q)for q in T0[a][0][2].flat]).reshape(64,4,2,2)
    R=np.stack([amat(q)for q in T0[b][0][3].flat]).reshape(64,4,2,2)
    if a==2:
       # Transpose only the physical placement of outer block indices.
       # W has box labels (k,i); output map C_{i,k}=R0[:,i]*P*L2[:,k].
       M=np.empty((48,16,2,2,2,2),object)
       for h in range(48):
         D=slice(starts[h],starts[h+1])
         for i,k in product(range(4),repeat=2):
           M[h,4*i+k]=np.einsum('uax,uyb->abxy',R[D,i],L[D,k]) if False else sum(
             v[:,:,None,None]*w[None,None,:,:]for v,w in zip(R[D,i],L[D,k]))
           # current layout a,x,y,b -> a,b,x,y
           M[h,4*i+k]=M[h,4*i+k].transpose(0,3,1,2).copy()
    else:
       M=np.empty((48,16,2,2,2,2),object)
       for h in range(48):
         D=slice(starts[h],starts[h+1])
         for i,k in product(range(4),repeat=2):
           H=sum(v[:,:,None,None]*w[None,None,:,:]for v,w in zip(L[D,i],R[D,k]))
           M[h,4*i+k]=H.transpose(0,3,1,2)
    F.append(M.reshape(48,16,4,4))
 O=[]
 for h in range(48):
    ints=[];sc=[]
    for a in range(3):
       X=F[a][h];d=lcm(*(int(Rational(q).q) for q in X.flat));Y=np.array([int(q*d)for q in X.flat],object).reshape(X.shape)
       g=gcd(*map(int,Y.flat));assert g
       sc.append(Rational(g,d));ints.append(Y//g)
    S=sc[0]*sc[1]*sc[2]
    print(h,sc,S,flush=True)
    O.append(dict(slot=h,content=str(S),integer_primitive_outer_maps=[A.tolist()for A in ints]))
 Q=dict(source='D887 independent local parameters with t=phi and opposite reciprocal on middle',ring='Z[phi]',all_primitive_outer_map_contents=O,
        no_fraction_after_redistribution=all(Rational(A['content']).q==1 for A in O))
 s=json.dumps(Q,separators=(',',':'))+'\n'
 Path('scout-D1045-DPS48-noncentral-eisenstein-block-integer-tape.json').write_text(s)
 print(Q['no_fraction_after_redistribution'],flush=True)
if __name__=='__main__':main()
