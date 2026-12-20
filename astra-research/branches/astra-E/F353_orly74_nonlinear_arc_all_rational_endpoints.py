"""Exact minor polynomials and all rational shortening candidates on each reconstructed stock arc."""
from collections import Counter
from itertools import product,combinations
from fractions import Fraction
from flint import fmpq,fmpq_poly,fmpq_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F299_stock_268_oblique_crop_completion import merge
from F318_double_axis_crop_full_B_border_completion import put_exact
from F175_r45_independent_receiver_atlas import p
import json,time,sys,hashlib
zero=fmpq_poly();one=fmpq_poly([1])
def primitive(V):
    g=zero
    for U in V:
       if U:g=g.gcd(U)if g else U
       if g and g.degree()==0:break
    assert g
    return [U//g for U in V]
def det(M):
    # Fraction-free Bareiss with inexpensive pivot-degree selection.
    U=[L[:]for L in M];n=len(U);prev=one;s=1
    for i in range(n-1):
       q=min(((U[a][b].degree(),a,b)for a in range(i,n)for b in range(i,n)if U[a][b]),default=None)
       if q is None:return zero
       _,j,k=q
       if j!=i:U[i],U[j]=U[j],U[i];s=-s
       if k!=i:
          for W in U:W[i],W[k]=W[k],W[i]
          s=-s
       V=U[i];u=V[i]
       if u==prev and not any(U[j][i]for j in range(i+1,n)):
          prev=u;continue
       for j in range(i+1,n):
          W=U[j];w=W[i]
          for k in range(i+1,n):
             if W[k] or w and V[k]:
                 A=u*W[k]-w*V[k]
                 if A:
                    if prev==one:W[k]=A
                    else:
                       G,R=divmod(A,prev);assert not R
                       W[k]=G
                 else:W[k]=zero
             else:W[k]=zero
          W[i]=zero
       prev=u
    return s*U[-1][-1]
def run(name):
   t0=time.perf_counter();J=json.loads((p/name).read_text());q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=[len(U[0])for U in (A,B,C)];res=[]
   U=fmpq_mat([[A[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))]);B0=fmpq_mat(B);goal=U*B0
   I=ys(U.transpose());assert len(I)==n
   for rec in J['arc_records']:
      if not rec.get('exact'):continue
      tag=rec['tag'];den=fmpq_poly([fmpq(w)for w in rec['denominator']]);W=[]
      for S in rec['numerators']:
         U0=fmpq_poly()
         for i,w in S:U0[i]=fmpq(w)
         W.append(U0)
      A1=[primitive(W[g*a:(g+1)*a])for g in range(n)]
      B1=[W[n*a+g*b:n*a+(g+1)*b]for g in range(n)]
      N=[[A1[g][i]*C[g][j]for g in range(n)]for k in I for i,j in [divmod(k,c)]]
      D=det(N);assert D and D(0)
      for z in [0,1,-1,2]:assert D(z)==fmpq_mat([[V(z)for V in W]for W in N]).det()
      roots=Counter();rM=[s for s,g in D.roots()];rD=[s for s,g in den.roots()]
      for t in rM:roots[t]+=1
      for t in rD:roots[t]+=1
      for B0 in B1:
          g=zero
          for p0 in B0:
             if p0:g=g.gcd(p0)if g else p0
             if g and g.degree()==0:break
          assert g
          for t,k in g.roots():roots[t]+=1
      for x,y in combinations(A1,2):
          g=zero
          for i,j in combinations(range(a),2):
             u=x[i]*y[j]-x[j]*y[i]
             if u:g=g.gcd(u)if g else u
             if g and g.degree()==0:break
          assert g
          for t,k in g.roots():roots[t]+=1
      R=[];best=n;archives=[]
      for t in [*sorted(set(roots)|{fmpq(1),fmpq(-1),fmpq(2)}),None]:
         L=[[u(t)for u in V]if t is not None else [u[max(U.degree()for U in V)]for u in V]for V in A1]
         Z=fmpq_mat([[L[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))]);G=ys(Z);P=cols(Z,G);Q=ys(P.transpose());Y=rows(P,Q).inv()*rows(goal,Q)
         if P*Y!=goal:R.append([str(t),None,len(G)]);continue
         U0=[[L[g],W,C[g]]for g,W in zip(G,Y.tolist(),strict=True)];H,v=merge(U0);n0=len(H);R.append([str(t),n0,len(G)])
         if n0<best:
            file=f'2x6x8_m{n0}_Q_F353-nonlinear-stock-endpoint-tag{tag}.txt.gz';h0=put_exact(q,H,file);archives.append([file,h0,n0,str(t)]);best=n0;print('FOUND',archives[-1],time.perf_counter()-t0,flush=True)
      rr=dict(tag=tag,dya_minor_degree=D.degree(),dyad_minor_coeffs=[str(w)for w in D.coeffs()],rational_minor_parameters=list(map(str,rM)),old_poles=list(map(str,rD)),all_candidates=R,physical_exact_archives=archives,best=best)
      res.append(rr);print({a:b for a,b in rr.items()if a!='dyad_minor_coeffs'},time.perf_counter()-t0,flush=True)
      (p/'F353-ORLY74-NONLINEAR-ARCS-ALL-RATIONAL-ENDPOINTS.json').write_text(json.dumps(dict(records=res,source=name,seconds=time.perf_counter()-t0,scope='For exact known rational arcs at fixed C, clear termwise A-coordinate gcd so every projective limit is defined. Any rank drop of the complete dyad matrix must zero its pinned polynomial minor. Add all rational B-zero and A-proportionality roots, original poles and infinity; re-solve exact B at each candidate.'),indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1])
