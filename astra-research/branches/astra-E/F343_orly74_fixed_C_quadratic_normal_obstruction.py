"""Normal quadratic obstruction after eliminating B exactly in fixed-C stock chart."""
from collections import Counter
from itertools import product,combinations_with_replacement
from flint import nmod_mat,fmpq,fmpq_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F175_r45_independent_receiver_atlas import p
import json,time,sys

def ncols(Y,pr):
    return nmod_mat(Y.nrows(),Y.ncols(),[rational_mod(w,pr)for w in Y.entries()],pr)
def run(tangent,lines,pr):
   tick=time.perf_counter();J=json.loads((p/tangent).read_text());K=json.loads((p/lines).read_text());assert J['fixed']==2 and J['exact_nullity']==50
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
   R,r=A0.rref();base=d-50
   V= [list(map(int,L[d:]))for L in R.tolist()[base:r]]
   assert all(not any(L[:d])for L in R.tolist()[base:r])
   out=dict(source=J['stock'],modulus=pr,linear_rank_over_Q=base,dimension=15,complement=K['complement'],monomials=z,quadratic_obstruction_rank_lower=r-base,full_residual_rank_mod=r,modular_obstructions=V,seconds=time.perf_counter()-tick,
    scope='A varies in normalized fixed-C chart; B solved over an invertible dyad pivot. Quotient quadratic second-order correction by the full normalized linear derivative. A modular excess over separately certified exact linear rank proves at least that many independent characteristic-zero obstructions. Modular equations are a scout for the rational family geometry.')
   (p/f'F343-ORLY74-FIXED-C-NORMAL-QUADRATIC-OBSTRUCTIONS-p{pr}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v if k not in ('monomials','modular_obstructions')else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3]))
