#!/usr/bin/env python3
"""Compute arithmetic contents before identifying vertex coefficient fields."""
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
 x0,x1,x2=[Symbol("t"+str(a))for a in range(3)];Q=QQ.frac_field(x0,x1,x2);w0,w1,w2=map(Q.from_sympy,(x0,x1,x2))
 mod=model()
 def C0(A,x,y):return sum((Q.from_sympy(Rational(str(q)))*x**int(i)*y**int(j) for (i,j),q in A.to_dict().items()),Q.zero)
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
 def sf(x):return str(Q.to_sympy(x))
 J=json.loads(Path('verify-D887-DPS48-five-parameter-splice.json').read_text())
 starts=np.cumsum([0]+J['channels_per_slot'])
 def tape(P,x,y,a,den):
    K=np.full((64,4),Q.zero,dtype=object)
    for (i,j),L in P:
       U=(x**i if i else Q.one)*(y**j if j else Q.one)/den
       for k,q in L:K.flat[k]+=U*Q.convert(q)
    return K
 opts=[[(w0,Q.one/w0)],[(Q.one/w1,w1)],[(w2,Q.one/w2)]]
 T0=[]
 for a,Z in enumerate(J['local_vertex_tapes']):
    V=[]
    for x,y in opts[a]:
       if a==0:
          b=(y+Q.one)/(y-Q.one);A=-(b+Q.one)/x-Q.one
          u=(A+b)/Q.convert(2);v=(A-b)/Q.convert(4)
       elif a==1:
          u=-Q.one-x;v=Q.zero
       else:
          b=(y+Q.one)/(y-Q.one);u=y*(Q.one-x)/(y-Q.one)-Q.one;v=(u-b)/Q.convert(2)
       d=sum((Q.convert(c)*(u**i if i else Q.one)*(v**j if j else Q.one) for (i,j),c in J['denominators'][a]),Q.zero)*Q.convert(Z['scale'])
       if not d:continue
       A,D=[tape(Z[k],u,v,a,d)for k in ('L_channels','R_channels')]
       PA=[np.outer(A[i],D[i])for i in range(32)]
       PA=[M/sum(np.diag(M))for M in PA]
       H=exceptional(x,a)@align(PA,canon(x,y,a))
       b=H@A.T;e=D@inv(H)
       V.append((x,y,b.T,e));print('vertex',a,sf(x),sf(y),flush=True)
    T0.append(V)
 from math import lcm,gcd
 def cnormal(V):
    A=[v.numer for v in V if v];B=[v.denom for v in V if v]
    if not A:raise ArithmeticError('zero atom')
    N=A[0];D=B[0]
    for v in A[1:]:N=N.gcd(v)
    for v in B[1:]:D=D.lcm(v)
    c=Q.from_sympy(N.as_expr()/D.as_expr())
    A=[v/c for v in V]
    assert all(all(not any(k) for k in v.denom.to_dict()) for v in A)
    dc=lcm(*((q/v.denom.LC).denominator for v in A for q in v.numer.to_dict().values()))
    zz=[v*dc for v in A];c=c/dc
    d0=gcd(*(int(q/v.denom.LC)for v in zz for q in v.numer.to_dict().values()))
    if d0>1:zz=[v/d0 for v in zz];c=c*d0
    return c,zz
 def fmt(v):
   # Each denominator is an integer times factors  t_a or t_a-1 after peeling.
   F=v.denom;R=F.ring;powers=[]
   for Z in R.gens:
      a=b=0
      while F%Z==0:F=F//Z;a+=1
      while F%(Z-1)==0:F=F//(Z-1);b+=1
      powers.extend((a,b))
   return dict(powers=powers,remaining=str(F.as_expr()),coeffs=[[list(k),str(q)]for k,q in sorted(v.numer.to_dict().items())])
 H=[]
 for a in range(3):
    b=(a+1)%3
    U=T0[a][0][2];V=T0[b][0][3]
    H.append([cnormal((U[starts[h]:starts[h+1]].T@V[starts[h]:starts[h+1]]).reshape(-1))for h in range(48)])
    print('leg',a,'ready',flush=True)
 O=[]
 for i in range(48):
   c=H[0][i][0]*H[1][i][0]*H[2][i][0]
   d=fmt(c)
   print(i,'content',sf(c),flush=True)
   O.append(dict(slot=i,content=d,individual_contents=[fmt(H[j][i][0])for j in range(3)],
        primitive_coefficients=[[fmt(v)for v in H[a][i][1]]for a in range(3)]))
 r=dict(param='independent spectra (t0,1/t0),(1/t1,t1),(t2,1/t2)',slots=O)
 Path('scout-D1065-DPS48-independent-vertex-arithmetic-tape.json').write_text(json.dumps(r,separators=(',',':'))+'\n')
if __name__=='__main__':main()
