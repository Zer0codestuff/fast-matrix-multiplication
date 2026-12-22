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
 ex=[exceptional(-Q.one,a)for a in (0,1)]
 ext=[canon(-Q.one,-Q.one,a)for a in (0,1)]
 U=setm(T[:,0])/Q.convert(ds[0])
 O=[]
 for x,y in product([w,-w,w*w,-w*w,Q.convert(-1),Q.convert(3)],repeat=2):
    if (y-Q.one)==Q.zero or (x-Q.one)==Q.zero or val(x-Q.one)!=val(y-Q.one):continue
    B=(y+Q.one)/(y-Q.one);X=y*(Q.one-x)/(y-Q.one)-Q.one;Q0=(X-B)/Q.convert(2)
    D=sum((Q.from_sympy(Rational(str(q)))*X**i*Q0**j for (i,j),q in den),Q.zero)
    if not D:continue
    V,W=cm(Y,X,Q0).transpose(1,0,2,3)/D
    V=V/Q.convert(ds[1]);W=W/Q.convert(ds[2])
    PP=[(U,V,W),(V,W,U),(W,U,V)]
    ca=canon(x,y,2)
    src=[list(a[:32]@b[:32]@c[:32])for a,b,c in PP]
    Hs=[exceptional(-Q.one,0)@align(src[0],ext[0]),exceptional(-Q.one,1)@align(src[1],ext[1]),exceptional(x,2)@align(src[2],ca)]
    iii=[inv(H)for H in Hs]
    G=[Hs[a]@A@iii[(a+1)%3]for a,A in enumerate((U,V,W))]
    w0=[[min(val(q)for q in F[i].flat)for F in G]for i in range(48)]
    vv=list(map(sum,w0));assert min(vv[:32])>=0, (sf(x),sf(y),vv[:32])
    bad=[i for i in range(32,48)if vv[i]<0]
    d=dict(x=sf(x),y=sf(y),minimum_valuation=min(vv),bad_slots=bad,all_atom_minimum_valuations=vv)
    print(sf(x),sf(y),min(vv),len(bad),flush=True)
    O.append(d)
    if not bad:
       d['gauged_factors']=[[[list(map(str,f.to_list()))for f in G[a][i].flat]for a in range(3)]for i in range(48)]
       print('POTENTIAL POSITIVE: mechanical Q(zeta3) exact replay required',flush=True)
    Path('scout-D1029-DPS48-Qzeta3-integral-lift.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
