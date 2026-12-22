#!/usr/bin/env python3
"""Uniform one-parameter polar-packet normal form, rank 11 vs border 8."""
from pathlib import Path
src=Path('scout_D1209_DPS48_D887_one_pole_finite_groups.py').read_text()
import sys;sys.argv.append('--generic')
exec(src[:src.index(chr(10)+'O=[]')])
from sympy import Poly,QQ
from random import Random
B0=Poly(v0+1,v0,domain=QQ)
def global_unit(f):
   if not f:return False
   X=Poly(f,v0,domain=QQ)
   while X.degree()>0 and not X.rem(B0):X=X.exquo(B0)
   return X.degree()==0
def check_den(E):return all(global_unit(K.to_sympy(x.denom))for x in E.flat)
def coeff(q,w):
   p=K.to_sympy(q).subs(v0,w);return K.convert(p)
def pivot_minor(X,k,w):
   F=np.array([[coeff(z,w)for z in row]for row in X],object)
   F0=mat(F)
   _,I=F0.transpose().rref();I=list(I[:k])
   if len(I)<k:return None
   _,J=mat(F[I]).rref();J=list(J[:k]);assert len(J)==k
   d=mat(X[np.ix_(I,J)]).det();assert d
   return d,I,J
def minor_cover(X,k):
   gcd=Poly(0,v0,domain=QQ); tests=[]
   assert check_den(X)
   for w0 in [0,1,-2,2,3,4,5]:
      v=pivot_minor(X,k,w0)
      if v is None:continue
      d,I,J=v;gcd=gcd.gcd(Poly(K.to_sympy(d.numer),v0,domain=QQ))
      tests.append([I,J,cast(d)])
      if global_unit(gcd.as_expr()):break
   return dict(k=k,gcd=str(gcd.as_expr()),unit=global_unit(gcd.as_expr()),witness=tests)
def minor(X,a,n):print(a,n,X['gcd'],flush=True)
OO=[]
for a in [0,2]:
 b=0 if a==0 else 1
 c,d=[i for i in range(3)if i!=b]
 A=[make(i,K.convert(v0),None)if a==i else make(i,0,0)for i in range(3)]
 L=np.array([[fac(A,h,i)for i in range(3)]for h in range(32,48)],object)
 Q=np.array([[min(ord0(q)for q in row)for row in rr]for rr in L])
 U=np.array([[m/t0**int(k)for m,k in zip(n,r)]for n,r in zip(L,Q)],object)
 E=np.array([[[jet(v,0)for v in m]for m in n]for n in U],object)
 G=groups([normal(v)for v in E[:,b]])
 Cg=[]
 for k,J0 in enumerate(G):
   I=[i-32 for i in J0]; U1=U[I,b]
   p0=next(i for i,v in enumerate(E[I[0],b])if v and all(global_unit(K.to_sympy(E[h,b,i].numer))for h in I))
   assert all(E[i,b,p0]for i in I)
   C0=U[I,c]*U1[:,p0,None];D0=U[I,d];B0u=np.array([r/r[p0]for r in U1],object)
   lc,ld,lb=[np.array([[jet(v,0)for v in r]for r in Z],object)for Z in (C0,D0,B0u)]
   jc,jd,jb=[np.array([[jet(v,1)for v in r]for r in Z],object)for Z in (C0,D0,B0u)]
   if not all(np.array_equal(v,lb[0])for v in lb):
      print('FAILED',a,k,J0,p0,[[cast(q)for q in row]for row in E[I,b]],[[cast(q)for q in row]for row in lb],flush=True)
      raise AssertionError('normalized common ray')
   P=lc[:,:,None]*ld[:,None,:]
   assert not any(sum(P).flat)
   M=jc.T@ld+lc.T@jd
   P=P.reshape(8,256)
   Jet=jb.T@P
   V=np.concatenate([Jet,lb[0,:,None]*M.reshape(1,256)],axis=0)
   # Generic upper-rank on polynomial matrices is a true identity everywhere in this localization.
   assert span_rank(lc)==span_rank(ld)==span_rank(M)==4
   assert span_rank(Jet)==6
   assert span_rank(np.concatenate((lc,M.T),axis=0))==4
   assert span_rank(np.concatenate((Jet,lb[0,:,None]*M.reshape(1,256)),axis=0))==7
   local={}
   for tag,X,m in [('b4',lc,4),('c04',ld,4),('m4',M,4),('main7',P,7),('jet6',Jet,6),
                 ('c0+cM8',np.concatenate((ld,M),axis=0),8)]:
      local[tag]=minor_cover(X,m);minor(local[tag],a,(k,tag))
   for h0 in range(8):
      tag=f'no_principal_{h0}';local[tag]=minor_cover(np.vstack([Jet,P[h0]]),7);minor(local[tag],a,(k,tag))
   gb,gc=[d0[k0]['witness'][0][1] for d0,k0 in [(local,'b4'),(local,'c04')]]
   def wedge(x,y,J):return [x[i]*y[j]-x[j]*y[i]for i,j in combinations(J,2)]
   Z=np.array([[u*v for u,v in product(wedge(lc[i],lc[j],gb),wedge(ld[i],ld[j],gc))]
       for i,j in combinations(range(7),2)],object)
   assert not any(sum(Z).flat)
   local['wedge20']=minor_cover(Z,20);minor(local['wedge20'],a,(k,'wedge20'))
   finite=[Jet.reshape(16,16,16)+lb[0,:,None,None]*M[None,:,:]]
   CF=np.moveaxis(finite[0],2,0).reshape(16,256)
   local['cflatten8']=minor_cover(CF,8);minor(local['cflatten8'],a,(k,'cflatten8'))
   Cg.append(dict(group=J0,normal_a_pos=p0,unit_conditions=local))
 OO.append(dict(a=a,cases=Cg))
s=json.dumps(OO,indent=2)+'\n';p=Path('verify-D1215-DPS48-D887-one-pole-uniform-gaps.json');p.write_text(s);print(sha256(s.encode()).hexdigest())
