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
 bparam=[]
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
       if a==1:bparam.append((u,v,H,inv(H),Z))
       V.append((x,y,b.T,e));print('vertex',a,sf(x),sf(y),flush=True)
    T0.append(V)
 from math import lcm,gcd
 Tm=np.array([[0,-1],[1,1]],object)
 def amat(q):
     v=[Rational(str(x))for x in q.to_list()]
     if not v:return np.zeros((2,2),object)
     if len(v)==1:return v[0]*np.eye(2,dtype=object)
     return Tm*v[0]+np.eye(2,dtype=object)*v[1]
 def makemaps(t):
    cur=[T0[a][0]for a in range(3)]
    u,v,H,Hi,Z=bparam[0]
    u+=Q.convert(t)
    d=sum((Q.convert(c)*u**i*v**j for (i,j),c in J['denominators'][1]),Q.zero)*Q.convert(Z['scale'])
    A,D=[tape(Z[k],u,v,1,d)for k in ('L_channels','R_channels')]
    cur[1]=(cur[1][0],cur[1][1],(H@A.T).T,D@Hi)
    # G0*U*G1^-1; tensor product with left and right regular action on every block.
    F=[]
    for a in range(3):
       b=(a+1)%3
       L=np.stack([amat(q)for q in cur[a][2].flat]).reshape(64,4,2,2)
       R=np.stack([amat(q)for q in cur[b][3].flat]).reshape(64,4,2,2)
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
    return F
 maps=makemaps(0)
 raw0=Path('scout-D1045-DPS48-noncentral-eisenstein-block-integer-tape.json')
 rawn=json.loads(raw0.read_bytes())['all_primitive_outer_map_contents']
 sc=np.empty((48,3),object)
 for h,a in product(range(48),range(3)):
    v=maps[a][h];w0=np.array(rawn[h]['integer_primitive_outer_maps'][a],object)
    j=next(j for j,z in enumerate(w0.flat)if z)
    sc[h,a]=v.flat[j]/w0.flat[j]
    assert np.array_equal(v,sc[h,a]*w0)
 r0=Path('verify-D1046-DPS48-all-ring-336-Eisenstein-block-tape.json')
 ref=np.array([v['integer_primitive_outer_maps']for v in json.loads(r0.read_text())['all_primitive_outer_map_contents']],object)
 def repair(X):
    Y=np.array([X[a]for a in range(3)],object).transpose(1,0,2,3,4)
    for h,a in product(range(48),range(3)):Y[h,a]=Y[h,a]/sc[h,a]
    Z=Y.reshape(48,3,16,2,2,2,2)
    I0=[[1,0],[Rational(-2,7),Rational(1,7)]]
    M0=[[1,0],[2,7]]
    I1=[[1,Rational(-3,7)],[0,Rational(1,7)]]
    M1=[[1,3],[0,7]]
    V=Z[40,0].copy();W=Z[40,2].copy()
    for b,a,d,i,j in product(range(16),range(2),range(2),range(2),range(2)):
        Z[40,0,b,a,d,i,j]=sum(I0[a][c]*V[b,c,d,i,j]for c in range(2))
        Z[40,2,b,i,j,a,d]=sum(W[b,i,j,c,d]*M0[c][a]for c in range(2))/7
    V=Z[42,1].copy();W=Z[42,2].copy()
    for b,a,d,i,j in product(range(16),range(2),range(2),range(2),range(2)):
        Z[42,1,b,a,d,i,j]=sum(V[b,a,c,i,j]*I1[c][d]for c in range(2))
        Z[42,2,b,i,j,a,d]=sum(W[b,i,j,a,c]*M1[d][c]for c in range(2))/7
    return Y
 assert np.array_equal(repair(maps),ref)
 A=np.array([[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]],np.int64).astype(object)
 B=np.array([[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]],np.int64).astype(object)
 C=np.array([[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]],np.int64).astype(object)
 ord=np.array([8*(2*i+r)+2*j+s for i,j,r,s in product(range(4),range(4),range(2),range(2))])
 def factors(X):
    Z=np.zeros((48,7,3,64),object)
    for h in range(48):
       F=X[h]
       raw=np.stack((A@F[0],B@F[1],(F[2]@C.T).transpose(0,2,1)),axis=2).transpose(1,2,0,3).reshape(7,3,64)
       for j,k in enumerate(ord):Z[h,:,:,k]=raw[:,:,j]
    return Z.reshape(336,3,64)
 source=Path('verify-D1046-DPS48-all-ring-336-Eisenstein.json')
 Y=np.array(json.loads(source.read_text())['term_factors'],object)
 X=factors(repair(maps))
 norm=np.empty((336,3),object)
 for h,a in product(range(336),range(3)):
    k=next(i for i,v in enumerate(X[h,a])if v)
    v=Rational(Y[h,a,k])/X[h,a,k];assert v and np.array_equal(X[h,a]*v,Y[h,a])
    norm[h,a]=v
 assert all(a*b*c==1 for a,b,c in norm)
 nodes=[0,1,-1,2];values=[]
 for t in nodes:
    Z=X.copy()if t==0 else factors(repair(makemaps(t)))
    Z=Z*norm[:,:,None]
    Z[:,:2,:]*=t*t-t+1
    assert np.array_equal(Z[:,2,:],Y[:,2,:])
    values.append(Z)
    print('specialization',t,'checked',flush=True)
 M=Matrix([[t**j for j in range(4)]for t in nodes]).inv()
 coeff=np.stack([sum(c*v for c,v in zip(row,values))for row in M.tolist()])
 assert np.array_equal(coeff[0],Y)
 assert not any(coeff[1:, :,2,:].ravel())
 # Track only packets of actual changed displayed products.
 Q0=np.stack([Y,-Y,Y,np.zeros_like(Y)])
 Q0[1:,:,2,:]=0
 mask=np.any(coeff!=Q0,axis=(0,2,3))
 live=[h for h in range(48)if any(mask[7*h:7*h+7])]
 scale=[lcm(*(int(Rational(v).q)for v in coeff[:,:,a,:].ravel()))for a in range(3)]
 A0=np.stack([[np.array(C[:,a,:]*scale[a],np.int64)for a in range(3)]for C in coeff])
 assert all(abs(int(v))<2**31 for v in A0.ravel())
 AN=np.max(abs(A0),axis=(0,3))
 lim=16*sum(int(a)*int(b)*int(c)for a,b,c in AN.T)
 assert lim<2**62
 J=[np.zeros((4096,64),np.int64)for _ in range(7)]
 for i,j in product(range(4),repeat=2):
    K=(A0[i,0,:,:,None]*A0[j,1,:,None,:]).reshape(336,4096)
    J[i+j]+=K.T@A0[0,2]
 E=np.zeros((4096,64),np.int64)
 for i,j,k in product(range(8),repeat=3):
    E[(8*i+j)*64+8*j+k,8*i+k]=scale[0]*scale[1]*scale[2]
 for d,e in enumerate([1,-2,3,-2,1,0,0]):
    assert np.array_equal(J[d],e*E),(d,np.count_nonzero(J[d]-e*E))
 from verify_D873_DPS48_full_tangent import mod
 PP=251;plane_moves=[]
 G=np.loadtxt('D1048-planes.in',np.int64).reshape(3,48,4,64)
 for h in live:
    for a in range(2):
      Q=mod(np.vstack([G[a,h],A0[1,a,7*h:7*h+7]+A0[0,a,7*h:7*h+7]])%PP,PP).rank()
      if Q>4:plane_moves.append([h,a,Q])
 assert len(live)==24 and plane_moves
 print('changed leaves',live,'products',int(mask.sum()),'projective plane moves',plane_moves,flush=True)
 def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
 rr=dict(denominator='(1-t+t^2) on factors A,B; 1 on C',leg_integer_scales=scale,
        full_replay_count=7*64**3,coefficient_degrees=7,max_bound=lim,
        changed_leaf_support=live,changed_products=[int(j)for j in np.flatnonzero(mask)],
        plane_move_ranks_mod251=plane_moves,sources=[(f.name,sha(f))for f in (raw0,r0,source)],
        changed_abc_samples=[np.array(A0[:, :, j, :],dtype=int).tolist()for j in np.flatnonzero(mask)])
 s=json.dumps(rr,separators=(',',':'))+'\n';p=Path('verify-D1173-DPS48-original-24-leaf-mixed-arc.json');p.write_text(s)
 print(sha(p),flush=True)
if __name__=='__main__':
 import hashlib
 main()
