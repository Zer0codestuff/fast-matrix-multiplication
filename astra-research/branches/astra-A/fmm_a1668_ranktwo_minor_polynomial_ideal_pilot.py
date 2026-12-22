"""Finite-field pilot for rank-two correction residuals, verified only if lifted."""
from pathlib import Path
import itertools as it,json,random,sys,collections as co
import numpy as np
import sympy as sp
from flint import nmod_mat as Mat,nmod_mpoly_ctx
from fmm_a1631_double_L_full_wedge_balanced_bidegree import det
from fmm_a1667_ranktwo_square_chart_reference_coverage import build,affine,mons
from fmm_a1573_free_boundary_dyad_adjugate_pilot import piv
p=1009
def main(i,j,limit):
 D=json.loads(Path('FMM-A1666-original-ranktwo-correction-locus-probe.json').read_text())
 D0=D[i];phi=D0['slots'][j]['phi'];A=build(D0);rb=affine(D0['forms'],phi)
 rr=random.Random(632303+i*314+j)
 def mod(q):q=sp.Rational(q);return int(q.p)*pow(int(q.q),-1,p)%p
 A=[Mat([[mod(a)for a in row]for row in W.tolist()],p)for W in A];R=[[mod(a)for a in w]for w in rb.tolist()]
 assert len(R[0])==6
 C3=nmod_mpoly_ctx.get(('F','X','Y'),p);F,X,Y=C3.gens()
 C5=nmod_mpoly_ctx.get(tuple('v'+str(j)for j in range(5)),p);Z=C5.gens()
 cols=mons(6,5);ncol=len(cols);ix={t:i for i,t in enumerate(cols)};assert ncol==462
 def rng():return [rr.randint(-3,3)for _ in range(8)]
 def at(f,M,m=8,n=8):return sum((a*m for a,m in zip(f,M)),Mat(m,n,p))
 def pol(f):
    v=[sum(a*b for a,b in zip(u,f))%p for u in zip(*R)]
    return v[0]+sum(a*z for a,z in zip(v[1:],Z))
 orders=list(it.product(it.combinations(range(8),5),repeat=2))
 B0={};hist=co.Counter();rec=[];raw=[];charts=[];maxdeg=0
 def add(r):
    a=np.asarray(r,dtype=np.int64)
    for k in sorted(B0):
       if a[k]:a=(a-a[k]*B0[k])%p
    jj=np.flatnonzero(a)
    if not len(jj):return False
    k=int(jj[0]);B0[k]=(a*pow(int(a[k]),-1,p))%p
    return True
 for tr in range(limit):
    for _ in range(10):
       f=rng();N=at(f,A,9,8);rows=piv(N.transpose())
       if len(rows)==8:break
    else:continue
    P0=[[int(j==k)if j in rows else rr.randint(-3,3)for j in range(9)]for k in rows]
    P=Mat(P0,p);M=[P*A0 for A0 in A];T=at(phi,M)
    ref=[f for f in (rng()for _ in range(20))if at(f,M).det()]
    if not ref:continue
    charts.append(dict(P=P0))
    for f in ref[:5]:
      Gi=at(f,M).inv();H=T*Gi;ht=sum(int(H[k,k])for k in range(8))%p
      h2=sum(int(H[k,k])*int(H[l,l])-int(H[k,l])*int(H[l,k])for k,l in it.combinations(range(8),2))%p
      if (ht*ht-4*h2)%p==0:continue
      d=1-ht*F+h2*F*F;J=H*H-ht*H;assert H*J==-h2*H
      div=d*d
      for _ in range(5):
       u,v=rng(),rng();U,V=at(u,M)*Gi,at(v,M)*Gi;K0=U*V-V*U
       stack=[U*H*V-V*H*U,U*J*V-V*J*U,H*V-V*H,J*V-V*J,U*H-H*U,U*J-J*U]
       W=[[int(K0[i,j])*d+sum(int(A[i,j])*z for A,z in zip(stack,(F,F*F,-X,-F*X,-Y,-F*Y)))for j in range(8)]for i in range(8)]
       f0,u0,v0=map(pol,(f,u,v));rr.shuffle(orders)
       for rs,cs in orders[:120]:
          Q=det([[W[a][b]for b in cs]for a in rs],C3)
          if not Q:continue
          Q,rem=divmod(Q,div)
          assert not rem
          deg=Q.total_degree();assert deg<=6;maxdeg=max(maxdeg,deg)
          P0=sum(int(q)*f0**a*u0**b*v0**c for (a,b,c),q in Q.to_dict().items())
          if not P0:continue
          z=[0]*ncol
          for m,a in P0.to_dict().items():z[ix[m]]=int(a)
          if add(z):
             rec.append(dict(chart=len(charts)-1,f=f,u=u,v=v,rs=rs,cs=cs))
             raw.append(z)
          if len(B0)==ncol:break
       if len(B0)==ncol:break
      if len(B0)==ncol:break
    e=np.zeros(ncol,dtype=np.int64);e[0]=1
    for k in sorted(B0):
       if e[k]:e=(e-e[k]*B0[k])%p
    print(i,j,tr,'degree',maxdeg,'rank',len(B0),'unit',not np.any(e),flush=True)
    if not np.any(e):break
 with Path(f'FMM-A1668-ranktwo-minor-polynomial-ideal-pilot-{i}-{j}-clean.json').open('x')as file:
    json.dump(dict(i=i,j=j,phi=phi,cols=cols,affine_mod_basis=R,charts=charts,cert=rec,bank=raw,maxdeg=int(maxdeg),unit=bool(not np.any(e))),file)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
