"""Find rational rank-73 candidates on bivariate chart poles using augmented minors."""
from collections import Counter
from itertools import product,combinations
from fractions import Fraction
from flint import fmpq,fmpq_poly,fmpq_mat,fmpq_mpoly_ctx
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F299_stock_268_oblique_crop_completion import merge
from F318_double_axis_crop_full_B_border_completion import put_exact
from F353_orly74_nonlinear_arc_all_rational_endpoints import det,primitive
from F175_r45_independent_receiver_atlas import p
import json,time,sys
z=fmpq_poly();one=fmpq_poly([1]);t=fmpq_poly([0,1])
def sub(V,a,b,c,deg=None):
   if deg is None:deg=max((i+j for i,j in V),default=0)
   return sum((w*a**int(i)*b**int(j)*c**int(deg-i-j)for (i,j),w in V.items()),z)
def params(f):
   F=f.to_dict();d=max(i+j for i,j in F)
   if max(i for i,j in F)==1:
      a=fmpq_poly();b=fmpq_poly()
      for (i,j),w in F.items():
         if i:a[int(j)]=w
         else:b[int(j)]=w
      return -b,t*a,a
   if max(j for i,j in F)==1:
      a=fmpq_poly();b=fmpq_poly()
      for (i,j),w in F.items():
         if j:a[int(i)]=w
         else:b[int(i)]=w
      return t*a,-b,a
   if d==2:
      for x0 in [0,1,-1,2,-2,3,-3,fmpq('1/2'),fmpq('-1/2'),4,-4]:
         Y=sub(F,fmpq_poly([x0]),t,one)
         for y0,m in Y.roots():
             # f(x0+u,y0+t*u) = u L(t)+u² Q(t).
             L=fmpq_poly([sum(w*i*x0**(i-1)*y0**j for (i,j),w in F.items()if i),sum(w*j*x0**i*y0**(j-1)for (i,j),w in F.items()if j)])
             Q=fmpq_poly([F.get((2,0),0),F.get((1,1),0),F.get((0,2),0)])
             if Q and L:return x0*Q-L,y0*Q-t*L,Q
   return None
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
      assert G
      N0.extend((U//G).to_dict()for U in W)
   factors=D.factor()[1];tt=time.perf_counter();best=n;R=[]
   for gg,(f,m)in enumerate(factors):
      p0=params(f);desc=dict(factor=str(f),multiplicity=int(m),rationally_parameterized=bool(p0))
      if not p0:R.append(desc);continue
      A0,B0,C0=p0;assert not sub(f.to_dict(),A0,B0,C0)
      P=[]
      for i in range(n):
          X=N0[i*a:(i+1)*a];d=max(i+j for U in X for i,j in U);P.append(primitive([sub(U,A0,B0,C0,d)for U in X]))
      MN=[[P[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))]
      MA=[u+[fmpq_poly([w])for w in v]for u,v in zip(MN,target.tolist(),strict=True)]
      tries={None};bestM=None;history=[]
      for s in map(fmpq,[0,1,-1,2,-2,3,-3,4,-4,5]):
         K0=fmpq_mat([[u(s)for u in V]for V in MA]);I0=ys(K0);Z=cols(K0,I0);J0=ys(Z.transpose())
         r0=sum(i<n for i in I0);r1=len(I0);history.append([str(s),r0,r1]);tries.add(s)
         # Any rank<74 physical endpoint necessarily has augmented rank<74.
         if r1>=n:
            A1=[ [MA[i][j]for j in I0[:n]]for i in J0[:n]];D0=det(A1)
            if not D0 or not D0(s):
                J1=ys(cols(K0,I0[:n]).transpose());A1=[[MA[i][j]for j in I0[:n]]for i in J1];D0=det(A1)
            assert D0 and D0(s)
            for x,k in D0.roots():tries.add(x)
            desc.update(complete_rational_rank_sub74_screen=True,augmented_minor_degree=D0.degree(),pin=[list(I0[:n]),list(J0[:n])],minor_coeffs=[str(u)for u in D0.coeffs()]);bestM=D0;break
      legal=[];archives=[]
      for s in sorted(x for x in tries if x is not None)+[None]:
         N=[[u(s)for u in V]if s is not None else [u[max(a.degree()for a in V)]for u in V]for V in P]
         Q=fmpq_mat([[N[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))]);L=ys(Q);Z=cols(Q,L);I=ys(Z.transpose());Y=rows(Z,I).inv()*rows(target,I)
         if Z*Y!=target:legal.append([str(s),len(L),None]);continue
         U=[[N[g],w,C[g]]for g,w in zip(L,Y.tolist(),strict=True)];T0,_=merge(U);r=len(T0);legal.append([str(s),len(L),r])
         if r<best:
            f0=f'2x6x8_m{r}_Q_F355-bivariate-pole-factor{gg}.txt.gz';h0=put_exact(q,T0,f0);best=r;archives.append([f0,h0,r,str(s)]);print('FOUND',archives[-1],time.perf_counter()-tt,flush=True)
      desc.update(tested=legal,generic_sample_rank=history,compiled=archives);R.append(desc)
      print({k:v if k not in ('minor_coeffs','pin')else len(v)for k,v in desc.items()},time.perf_counter()-tt,flush=True)
      (p/(name.replace('F354','F355').replace('BIVARIATE-RATIONAL-CHART','BIVARIATE-POLE-ENDPOINTS'))).write_text(json.dumps(dict(chart=name,shape=q,best=best,boundaries=R,seconds=time.perf_counter()-tt,
       scope='Only rationally parameterized poles of the known bivariate chart; a pinned augmented dyad matrix minor of order74 gives a complete rational screen for rank≤73 there. Additional degenerations away from these pole components or alternate pointwise limits at intersections are not covered.'),indent=2)+'\n')
   print('complete factors',len(factors),best,time.perf_counter()-tt,flush=True)
if __name__=='__main__':run(sys.argv[1])
