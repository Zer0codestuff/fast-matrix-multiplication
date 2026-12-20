"""Finite exact-modular cubic obstruction via the previously replayed rational quadratic lifts."""
from collections import Counter
from itertools import product,combinations,combinations_with_replacement,permutations
from flint import nmod_mat,fmpq,fmpq_mat
from F258_stock_arithmetic_exact_beam import get
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F175_r45_independent_receiver_atlas import p
from F193_nine_column_exact_tangent_lift import rr
from F40_cross_group_rank_substitution import cols,rows,ys
import json,time,sys

def run(tangent,lines,quadratic,pr):
   tick=time.perf_counter();J=json.loads((p/tangent).read_text());K=json.loads((p/lines).read_text());L=json.loads((p/quadratic).read_text());assert L['exact_quadratic_lifts']==120
   q,T=get(J['stock']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=[len(U[0])for U in (A,B,C)];ab=a*c
   first=[next(i for i,w in enumerate(U)if w)for U in A];ids0=[(t,j,i)for t in range(n)for j,k in ((0,a),(1,b))for i in range(k)if j or i!=first[t]]
   idsA=[(t,i)for t,j,i in ids0 if j==0];ia=[i for i,(t,j,k)in enumerate(ids0)if j==0];d=len(idsA);dx=len(K['complement'])
   T0=[[rational_mod(w,pr)for w in V]for V in C];A0=[[rational_mod(w,pr)for w in V]for V in A]
   P=nmod_mat(ab,n,[(A0[g][i]*T0[g][j])%pr for i,j in product(range(a),range(c))for g in range(n)],pr)
   I=pv(P.transpose());assert len(I)==n;I0=[i for i in range(ab)if i not in set(I)]
   def rows0(U,R):return nmod_mat(len(R),U.ncols(),[U[i,j]for i in R for j in range(U.ncols())],pr)
   PI=rows0(P,I).inv();P0=rows0(P,I0)
   B0=nmod_mat(n,b,[rational_mod(w,pr)for V in B for w in V],pr)
   G=nmod_mat(ab,d,pr)
   for e,(g,i) in enumerate(idsA):
      for j,w in enumerate(T0[g]):G[i*c+j,e]=w
   E=rows0(G,I0)-P0*(PI*rows0(G,I))
   Diff=nmod_mat(len(I0)*b,d,pr)
   for e,(g,i)in enumerate(idsA):
      for j in range(len(I0)):
         u=E[j,e]
         if u:
            for k in range(b):
               w=B0[g,k]
               if w:Diff[j*b+k,e]=u*w
   base=d-50;I= L['chosen_rhs_pivots'];K0=L['chosen_linear_pivots'];N=nmod_mat(Diff.nrows(),len(K0),[Diff[i,j]for i in range(Diff.nrows())for j in K0],pr)
   C0=rows0(N,I).inv()
   def vary(S0):
      W=nmod_mat( ab,n,pr)
      for z,x in S0:
         g,i=idsA[z]
         for j,w in enumerate(T0[g]):
            if w:W[i*c+j,g]=x*w%pr
      # reconstruct original dyad pivot order independent of the derivative pivots I.
      R=PI*rows0(W,piv);return rows0(W,I0)-P0*R,R
   piv=pv(P.transpose());X=[]
   for ix in K['complement']:
       V={i:rational_mod(fmpq(w),pr)for i,w in J['exact_tangent'][ix]};X.append(vary([(k,V[i])for k,i in enumerate(ia)if i in V]))
   Y={tuple(o['monomial']):vary([(k,rational_mod(fmpq(w),pr))for k,w in o['correction']])for o in L['corrections']}
   def fun(inds):
      E1=nmod_mat(len(I0),n,pr);M1=nmod_mat(n,n,pr);E2=nmod_mat(len(I0),n,pr);M2=nmod_mat(n,n,pr)
      for i,w in inds:
         e,m=X[i];E1+=w*e;M1+=w*m
      it=[(i,j,u*v)for z,(i,u)in enumerate(inds)for j,v in inds[z:]]
      for i,j,w in it:
         e,m=Y[i,j];E2+=w*e;M2+=w*m
      v=M1*B0;Q=E1*(M2*B0-M1*v)+E2*v
      return nmod_mat(Diff.nrows(),1,Q.entries(),pr)
   R={}
   for i in range(dx):R[i,i,i]=fun([(i,1)])
   for i,j in combinations(range(dx),2):
      P0=fun([(i,1),(j,1)]);Q0=fun([(i,1),(j,-1)])
      a0=P0-R[i,i,i]-R[j,j,j];b0=Q0-R[i,i,i]+R[j,j,j]
      R[i,i,j]=((pr+1)//2)*(a0-b0);R[i,j,j]=((pr+1)//2)*(a0+b0)
   for i,j,k in combinations(range(dx),3):
      W=fun([(i,1),(j,1),(k,1)])
      for key in [(i,i,i),(j,j,j),(k,k,k),(i,i,j),(i,j,j),(i,i,k),(i,k,k),(j,j,k),(j,k,k)]:W-=R[key]
      R[i,j,k]=W
   T1=sorted(R);A1=nmod_mat(Diff.nrows(),len(T1),[R[z][i,0]for i in range(Diff.nrows())for z in T1],pr);del R
   X1=A1-N*(C0*rows0(A1,I));W,r=X1.rref()
   assert r==0
   A3=C0*rows0(A1,I)
   PA=fmpq_mat([[A[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))])
   PO=rows(PA,I0);PM=rows(PA,piv).inv();PB=fmpq_mat(B)
   def pencil(x):
       W=fmpq_mat(a,n)
       for z,v in x:
           g,i=idsA[z];W[i,g]=v
       U=fmpq_mat([[W[i,g]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))])
       M=PM*rows(U,piv);return rows(U,I0)-PO*M,M
   Z=[]
   for ix in K['complement']:
       V={i:fmpq(w)for i,w in J['exact_tangent'][ix]}
       Z.append(pencil([(k,V[i])for k,i in enumerate(ia)if i in V]))
   A2={tuple(o['monomial']):pencil([(k,fmpq(w))for k,w in o['correction']])for o in L['corrections']}
   B1=[M*PB for E,M in Z];B2={ix:M*PB for ix,(E,M)in A2.items()};H={(i,j):Z[i][1]*B1[j]for i,j in product(range(dx),repeat=2)}
   out=[]
   for col,ix in enumerate(T1):
       R=fmpq_mat(len(I0),b)
       for i in set(ix):
          W=list(ix);W.remove(i);W=tuple(W)
          R+=Z[i][0]*B2[W]+A2[W][0]*B1[i]
       for i,j,k in set(permutations(ix)):R-=Z[i][0]*H[j,k]
       Z0=[]
       for j,v in enumerate(K0):
          c0=int(A3[j,col])
          if c0:Z0.append((v,fmpq(str(rr(c0,pr)))))
       D0=pencil(Z0)[0]*PB
       assert R==D0,(ix,len(Z0))
       out.append(dict(monomial=ix,correction=[(i,str(w))for i,w in Z0]))
       if col%100==99:print('exact cubic coefficients',col+1,time.perf_counter()-tick,flush=True)
   D=dict(source=J['stock'],modulus=pr,direction_count=dx,lifts=len(out),all_exact_residual_entries=len(out)*Diff.nrows(),corrections=out,seconds=time.perf_counter()-tick,
      scope='Exact rational cubic lifts using exact quadratic normal correction already saved; every residual entry replayed over Q. No convergence or rank reduction asserted.')
   (p/f'F346-ORLY74-FIXED-C-CUBIC-EXACT-LIFT-p{pr}.json').write_text(json.dumps(D,separators=(',',':'))+'\n');print({k:v if k!='corrections'else len(v)for k,v in D.items()},flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]))
