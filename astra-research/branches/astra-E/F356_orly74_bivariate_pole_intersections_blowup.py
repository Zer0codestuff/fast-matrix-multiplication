"""Resolve rational intersections of Orly74 pole curves by exact projective blow-up directions."""
from collections import Counter
from itertools import product,combinations
from math import comb
from fractions import Fraction
from flint import fmpq,fmpq_poly,fmpq_mat,fmpq_mpoly_ctx
import sympy as sp
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F299_stock_268_oblique_crop_completion import merge
from F318_double_axis_crop_full_B_border_completion import put_exact
from F353_orly74_nonlinear_arc_all_rational_endpoints import det,primitive
from F355_orly74_bivariate_boundary_rational_endpoints import sub,z,t,one
from F175_r45_independent_receiver_atlas import p
import json,time,sys

def sym(F,x,y):
    return sum(sp.Rational(str(w))*x**int(i)*y**int(j)for (i,j),w in F.items())
def intersections(F):
    x,y=sp.symbols('x y');R=set()
    for a,b in combinations(F,2):
       A=sym(a,x,y);B=sym(b,x,y);r=sp.Poly(sp.resultant(A,B,y),x)
       if r.is_zero:continue
       p0=fmpq_poly(list(reversed([fmpq(str(w))for w in r.all_coeffs()])))
       for s,m in p0.roots():
          c0=sub(a,fmpq_poly([s]),t,one);c1=sub(b,fmpq_poly([s]),t,one)
          p1=c0.gcd(c1)if c0 and c1 else c0 or c1
          if p1:
             for v,u in p1.roots():R.add((s,v))
    return sorted(R)
def leading(V,x,y):
    Ds={}
    for (i,j),w in V.items():
       for a,b in product(range(i+1),range(j+1)):
          k=a+b;n=w*comb(i,a)*comb(j,b)*x**(i-a)*y**(j-b)
          if n:Ds[k]=Ds.get(k,z)+n*t**b
    return {i:w for i,w in Ds.items()if w}
def run(name):
   e=json.loads((p/name).read_text());assert e['exact'];q,T=get(e['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=[len(U[0])for U in (A,B,C)]
   O=fmpq_mat([[A[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))]);B0=fmpq_mat(B);target=O*B0
   ctxt=fmpq_mpoly_ctx.get(('x','y'))
   unpack=lambda U:{(int(i),int(j)):fmpq(w)for i,j,w in U}
   D=ctxt.from_dict(unpack(e['denominator']));Pols=[ctxt.from_dict(unpack(U))for U in e['numerators'][:n*a]];N0=[]
   for g in range(n):
      W=Pols[g*a:(g+1)*a];G=None
      for U in W:
         if U:G=G.gcd(U)if G is not None else U
         if G is not None and G.is_constant():break
      N0.append([(U//G).to_dict()for U in W])
   factors=[f.to_dict()for f,m in D.factor()[1]];points=intersections(factors);tt=time.perf_counter();best=n;R=[]
   print('rational pole intersections',[[str(x),str(y)]for x,y in points],flush=True)
   for g,(x,y) in enumerate(points):
      V=[];base=[]
      for i,P in enumerate(N0):
         L=[leading(U,x,y)for U in P];d=min(k for G in L for k in G);V.append(primitive([U.get(d,z)for U in L]))
         if d:base.append((i,d))
      MN=[[V[k][i]*C[k][j]for k in range(n)]for i,j in product(range(a),range(c))]
      MA=[u+[fmpq_poly([w])for w in v]for u,v in zip(MN,target.tolist(),strict=True)]
      tries={None};sat=[];pol=None
      for s in map(fmpq,[0,1,-1,2,-2,3,-3,4,-4,5]):
         K0=fmpq_mat([[u(s)for u in V]for V in MA]);I0=ys(K0);Z=cols(K0,I0);J0=ys(Z.transpose())
         r0=sum(i<n for i in I0);r1=len(I0);sat.append([str(s),r0,r1]);tries.add(s)
         if r1>=n:
            J1=ys(cols(K0,I0[:n]).transpose());A1=[[MA[i][j]for j in I0[:n]]for i in J1];D0=det(A1);assert D0 and D0(s)
            for x0,j in D0.roots():tries.add(x0)
            pol=[str(w)for w in D0.coeffs()];break
      visits=[];archives=[]
      for s in sorted(u for u in tries if u is not None)+[None]:
         L=[[u(s)for u in W]if s is not None else [u[max(a.degree()for a in W)]for u in W]for W in V]
         Q=fmpq_mat([[L[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))]);Z=ys(Q);G=cols(Q,Z);I=ys(G.transpose());Y=rows(G,I).inv()*rows(target,I)
         if G*Y!=target:visits.append([str(s),len(Z),None]);continue
         U=[[L[j],w,C[j]]for j,w in zip(Z,Y.tolist(),strict=True)];T0,_=merge(U);r=len(T0);visits.append([str(s),len(Z),r])
         if r<best:
            f0=f'2x6x8_m{r}_Q_F356-bivariate-basepoint{g}.txt.gz';h0=put_exact(q,T0,f0);best=r;archives.append([f0,h0,r,str(s)]);print('FOUND',archives[-1],time.perf_counter()-tt,flush=True)
      rr=dict(point=[str(x),str(y)],vanishing_A_slots=base,rational_slopes=visits,full_augmented_minor=pol,archives=archives);R.append(rr);print(rr,time.perf_counter()-tt,flush=True)
      (p/name.replace('F354','F356').replace('BIVARIATE-RATIONAL-CHART','BIVARIATE-POLE-INTERSECTION-BLOWUP')).write_text(json.dumps(dict(chart=name,results=R,best=best,seconds=time.perf_counter()-tt,
       scope='All rational intersections of distinct denominator components. First Taylor blowup of each primitive projective A-vector; all rational slopes bounded by a nonzero order74 augmented minor when present. Higher-order cancellation directions, divisor-affine nonintersections and points at infinity remain outside scope.'),indent=2)+'\n')
   print('complete',len(points),best,time.perf_counter()-tt,flush=True)
if __name__=='__main__':run(sys.argv[1])
