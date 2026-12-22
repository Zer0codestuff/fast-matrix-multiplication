#!/usr/bin/env python3
"""Exact finite part of each eight-atom polar circuit; ordinary recompression scout."""
from pathlib import Path
src=Path('scout_D1207_DPS48_D887_boundary_polar_groups.py').read_text()
exec(src[:src.index(chr(10)+'O=[]')])
from collections import Counter
import gzip

def jet(f,j):
    n=ord0(f)
    if n>j:return zero
    for i in range(n,j):
        f-=lead(f,i)*t0**i
    return lead(f,j)
def span_rank(L):return mat(np.array(L,object)).rank()
def affine_complement(X,Y,M):return mat(X).transpose().nullspace(),mat(Y).transpose().nullspace()
O=[]
R0=json.loads(gzip.decompress(Path('scout-D1199-DPS48-D887-compact-boundary-residuals.json.gz').read_bytes()))
for a in [0,2]:
 for j,u0 in enumerate([0,1,2,-2]):
   b=0 if a==0 else 1
   c,d=[i for i in range(3)if i!=b]
   A=[make(i,u0,None)if a==i else make(i,0,0)for i in range(3)]
   L=np.array([[fac(A,h,i)for i in range(3)]for h in range(32,48)],object)
   Q=np.array([[min(ord0(q)for q in row)for row in rr]for rr in L])
   U=np.array([[m/t0**int(k)for m,k in zip(n,r)]for n,r in zip(L,Q)],object)
   E=np.array([[[jet(v,0)for v in m]for m in n]for n in U],object)
   G=groups([normal(v)for v in E[:,b]])
   finite=[];V=[None]*2
   for k,J0 in enumerate(G):
     I=[i-32 for i in J0]; U1=U[I,b];p0=next(i for i,v in enumerate(E[I[0],b])if v)
     assert all(E[i,b,p0]for i in I)
     V[k]=[None]*4
     C0=U[I,c]*U1[:,p0,None];D0=U[I,d];B0=np.array([r/r[p0]for r in U1],object)
     lc,ld,lb=[np.array([[jet(v,0)for v in r]for r in Z],object)for Z in (C0,D0,B0)]
     jc,jd,jb=[np.array([[jet(v,1)for v in r]for r in Z],object)for Z in (C0,D0,B0)]
     assert all(np.array_equal(v,lb[0])for v in lb)
     P=lc[:,:,None]*ld[:,None,:]
     assert not any(sum(P).flat)
     assert span_rank(P.reshape(8,256))==7
     M=jc.T@ld+lc.T@jd
     T0=np.einsum('hi,hj,hk->ijk',jb,lc,ld,dtype=object,casting='unsafe') if False else sum(v[:,None,None]*p[None,:,:]for v,p in zip(jb,P))+lb[0,:,None,None]*M[None,:,:]
     Gc,Gd=[mat(X).nullspace()for X in [lc,ld]]
     C_left=np.array(Gc.to_list(),object);C_right=np.array(Gd.to_list(),object).T
     assert not any((C_left@M@C_right).flat)
     dimensions=(span_rank(lc),span_rank(ld),span_rank(M),span_rank(C_left@M),span_rank(M@C_right))
     nc=span_rank(np.concatenate((P.reshape(8,256),M.reshape(1,256)),axis=0))
     print(a,u0,'group',J0,'rank/side',dimensions,'M+dyads',nc,'first jet vec rank',span_rank(jb),flush=True)
     finite.append(dict(terms=J0,normal_a_pos=p0,B_C_M_Y_Z=dimensions,matrix_plus_dyads_rank=nc,first_jet_vec_rank=span_rank(jb),
          leading_group=[cast(q)for q in lb[0]],base_c=[[cast(q)for q in x]for x in lc],base_d=[[cast(q)for q in x]for x in ld],
          jet_b=[[cast(q)for q in x]for x in jb],M=[[cast(q)for q in x]for x in M]))
     V[k]=T0
   target=np.moveaxis(np.array([[[K.convert(QQ.convert(Rational(q)))for q in z]for z in y]for y in R0[(0 if a==0 else 4)+j]['residual']],object),b,0)
   assert np.array_equal(V[0]+V[1],target)
   O.append(dict(a=a,u=u0,repeat_factor_axis=b,remaining_axes=[c,d],groups=finite,checked_4096_canonical_coefficients=True))
out=Path('scout-D1209-DPS48-D887-one-pole-finite-groups.json');s=json.dumps(O,separators=(',',':'))+'\n';out.write_text(s);print(sha256(s.encode()).hexdigest())
