"""Normal quadratic obstruction after eliminating B exactly in fixed-C stock chart."""
from collections import Counter
from itertools import product,combinations_with_replacement
from flint import nmod_mat,fmpq,fmpq_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F175_r45_independent_receiver_atlas import p
from F193_nine_column_exact_tangent_lift import rr
import json,time,sys

def ncols(Y,pr):
    return nmod_mat(Y.nrows(),Y.ncols(),[rational_mod(w,pr)for w in Y.entries()],pr)
def run(tangent,lines,pr):
   tick=time.perf_counter();J=json.loads((p/tangent).read_text());K=json.loads((p/lines).read_text());assert J['fixed']==2 and J['exact_nullity'] is not None
   q,T=get(J['stock']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=[len(U[0])for U in (A,B,C)];ab=a*c
   first=[next(i for i,w in enumerate(U)if w)for U in A];ids0=[(t,j,i)for t in range(n)for j,k in ((0,a),(1,b))for i in range(k)if j or i!=first[t]]
   idsA=[(t,i)for t,j,i in ids0 if j==0];ia=[i for i,(t,j,k)in enumerate(ids0)if j==0]
   cols0={g:i for i,g in enumerate(idsA)};d=len(idsA);idsB={k:i for i,k in enumerate(ids0)}
   T0=[[rational_mod(w,pr)for w in V]for V in C];A0=[[rational_mod(w,pr)for w in V]for V in A]
   P=nmod_mat(ab,n,[(A0[g][i]*T0[g][j])%pr for i,j in product(range(a),range(c))for g in range(n)],pr)
   I=pv(P.transpose());assert len(I)==n
   I0=[i for i in range(ab)if i not in set(I)]
   def rows0(U,R):return nmod_mat(len(R),U.ncols(),[U[i,j]for i in R for j in range(U.ncols())],pr)
   PI=rows0(P,I).inv();P0=rows0(P,I0)
   B0=nmod_mat(n,b,[rational_mod(w,pr)for V in B for w in V],pr)
   # E-column shape = one dyad column change projected off pivot rows; D1(A)=E*B0.
   G=nmod_mat(ab,d,pr)
   for e,(g,i) in enumerate(idsA):
      for j,w in enumerate(T0[g]):G[i*c+j,e]=w
   R=P0*(PI*rows0(G,I));E=rows0(G,I0)-R
   Diff=nmod_mat(len(I0)*b,d,pr)
   for e,(g,i)in enumerate(idsA):
      for j in range(len(I0)):
         u=E[j,e]
         if u:
            for k in range(b):
               w=B0[g,k]
               if w:Diff[j*b+k,e]=u*w
   print('reduced derivative',Diff.nrows(),Diff.ncols(),time.perf_counter()-tick,flush=True)
   X=[]
   for ix in K['complement']:
       V={i:rational_mod(fmpq(w),pr)for i,w in J['exact_tangent'][ix]}
       Z=nmod_mat(ab,n,pr)
       for g in range(n):
          for i in range(a):
             e=idsB.get((g,0,i));w=0 if e is None else V.get(e,0)
             if w:
                for j,u in enumerate(T0[g]):
                   if u:Z[i*c+j,g]=w*u%pr
       M0=PI*rows0(Z,I);EE=rows0(Z,I0)-P0*M0
       assert not any((EE*B0).entries())
       X.append((EE,M0*B0))
   z=list(combinations_with_replacement(range(len(X)),2));Q=[]
   for i,j in z:
      u,v=X[i];w,s=X[j];Q.append((u*s if i==j else u*s+w*v).entries())
   k=len(Q)
   A0=nmod_mat(Diff.nrows(),Diff.ncols()+k,[u for i in range(Diff.nrows())for u in [*[Diff[i,j]for j in range(Diff.ncols())],*[A[i]for A in Q]]],pr)
   R,r=A0.rref();base=d-J['exact_nullity']
   V= [list(map(int,L[d:]))for L in R.tolist()[base:r]]
   assert all(not any(L[:d])for L in R.tolist()[base:r])
   assert r==base,(r,base)
   J0=pv(Diff);assert len(J0)==base
   L0=nmod_mat(Diff.nrows(),base,[Diff[i,j]for i in range(Diff.nrows())for j in J0],pr)
   I1=pv(L0.transpose());assert len(I1)==base
   RHS=nmod_mat(Diff.nrows(),k,[Q[j][i]for i in range(Diff.nrows())for j in range(k)],pr)
   Y=rows0(L0,I1).inv()*rows0(RHS,I1)
   assert L0*Y==RHS
   A1=[]
   for ix in K['complement']:
       V={i:fmpq(w)for i,w in J['exact_tangent'][ix]};A1.append([V.get(i,0)for i in ia])
   PA=fmpq_mat([[A[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))])
   PO=rows(PA,I0);PM=rows(PA,I).inv();PB=fmpq_mat(B)
   def pencil(x):
       W=fmpq_mat(a,n)
       for (g,i),v in zip(idsA,x,strict=True):W[i,g]=v
       U=fmpq_mat([[W[i,g]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))])
       M=PM*rows(U,I);return rows(U,I0)-PO*M,M
   Z=[(E0,M0*PB)for x in A1 for E0,M0 in [pencil(x)]];out=[]
   for j,(u,v)in enumerate(z):
      V=[fmpq(0)]*d
      for i,k0 in enumerate(J0):
         c0=int(Y[i,j])
         if c0:V[k0]=fmpq(str(rr(c0,pr)))
      W,MM=pencil(V);G=Z[u][0]*Z[v][1]
      if u!=v:G+=Z[v][0]*Z[u][1]
      assert W*PB==G,(u,v)
      cert=[(k,str(w))for k,w in enumerate(V)if w]
      out.append(dict(monomial=(u,v),correction=cert))
   result=dict(source=J['stock'],modulus=pr,linear_rank_over_Q=base,dimension=len(K['complement']),complement=K['complement'],exact_quadratic_lifts=len(out),all_exact_residual_entries=len(out)*Diff.nrows(),corrections=out,chosen_rhs_pivots=I1,chosen_linear_pivots=J0,seconds=time.perf_counter()-tick,
      scope='Exact rational reconstruction and full second-order replay for normalized A-varying chart at fixed C, solving B by exact dyad rows. No convergence or rank reduction asserted.')
   (p/f'F364-ORLY74-FIXED-C-EXACT-QUADRATIC-LIFTS-p{pr}.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
   print({k:v if k not in ('corrections','chosen_rhs_pivots','chosen_linear_pivots')else len(v)for k,v in result.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3]))
