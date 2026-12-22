"""Simultaneous balanced-factor obstruction: a full row or column of maximal minors."""
import itertools as it,json,random
import sympy as sp
from pathlib import Path
from flint import nmod_mat,nmod_mpoly_ctx
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1567_one_free_L_pair_shift_modular_hilbert_census import det_poly
p=1009
def main():
 H=exact();del H[(9,9,9)];rr=random.Random(74102955)
 B=next(z for z in json.loads(Path('FMM-A1606-boundary-large-plane-rank-obstruction-result.json').read_text())if z['axis']==0)
 C=json.loads(Path('FMM-A1613-rational-seven-plane-family-result.json').read_text())[0]
 E=json.loads(Path('FMM-A1616-seven-plane-exceptional-minor-repair-result.json').read_text())
 h=0;d=B;r=C['r']
 M=[nmod_mat([[int(H.get((k,i,j),0))%p for j in range(9)]for i in range(9)],p)for k in range(9)]
 L=nmod_mat([[int(i==j==8)for j in range(9)]for i in range(9)],p)
 Xctx=nmod_mpoly_ctx.get(('x','y','z'),p);X=Xctx.gens()
 def sat(x):
  x=sp.Rational(x);return int(x.p)*pow(int(x.q),-1,p)%p
 def mat(f):return sum((sat(z)*W for z,W in zip(f,M)),nmod_mat(9,9,p))
 R=[]
 for rec in E:
   if rec['rank']==9:continue
   z=sp.Rational(rec['z'])
   v0=[a+z*b for a,b in zip(d['v'],r)];base=sp.Matrix([d['f'],d['u'],v0])
   assert base.rank()==3
   bank=base;hits=[];cnt=0;zeros=0;hist={}
   for k in range(110):
      if k<6:F,U,V=base.tolist();w=d['witnesses'][k]['w']
      else:
         P=sp.Matrix([[rr.randint(-2,2)for _ in range(3)]for _ in range(3)])
         if not P.det():continue
         F,U,V=(P*base).tolist();w=[rr.randint(-2,2)for _ in range(8)]+[1]
      K0=bank.col_join(sp.Matrix([w]))
      if K0.rank()==bank.rank():continue
      N=mat(F)
      if not N.det():continue
      G=N.inv();A,B0,C0=[mat(z0)*G for z0 in (U,V,w)];C0+= L*G
      D0=[A*B0-B0*A,B0*C0-C0*B0,C0*A-A*C0]
      P=[[sum(int(V0[i,j])*q for V0,q in zip(D0,X))for j in range(9)]for i in range(9)]
      # Sample a rank-eight pencil member to choose a nonzero pivot axis.
      V0=D0[0]+2*D0[1]+3*D0[2]
      if V0.rank()!=8:continue
      from fmm_a1573_free_boundary_dyad_adjugate_pilot import piv
      cs=piv(V0);rs=piv(nmod_mat([[int(V0[i,j])for i in range(9)]for j in cs],p))
      def pminor(i,j):
          return det_poly([[P[a][b]for b in range(9)if b!=j]for a in range(9)if a!=i],Xctx)
      got=None
      i0=next(i for i in range(9)if i not in rs);j0=next(j for j in range(9)if j not in cs)
      cnt+=1
      for side,u,v in [(0,i0,j0),(1,i0,j0)]:
        f=pminor(u,v);assert f
        parts=[[u,v,str(f)]]
        for j in range(9):
            a,b=(u,j)if side==0 else (j,v)
            if (a,b)==(u,v):continue
            g=pminor(a,b)
            if not g:continue
            f=f.gcd(g)
            parts.append([a,b,str(g)])
            if f.total_degree()<4:break
        hist[str(f.total_degree())]=hist.get(str(f.total_degree()),0)+1
        if f.total_degree()<4:
            got=dict(side=side,degree=f.total_degree(),minors=parts);break
      if got is None:continue
      bank=K0;got.update(f=list(map(str,F)),u=list(map(str,U)),v=list(map(str,V)),w=w,h=h)
      hits.append(got)
      if bank.rank()==9:break
   R.append(dict(z=str(z),visited=cnt,gcd_hist=hist,rank=bank.rank(),hits=hits))
   print('z',z,'visited',cnt,'gcd hist',hist,'rank',bank.rank(),flush=True)
 with Path('FMM-A1621-balanced-paired-minor-gcd-joint-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
