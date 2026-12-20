"""Find rigorously exact rational A-pencils in new fixed-C tangent directions."""
from collections import Counter,defaultdict
from itertools import product,combinations
from fractions import Fraction
from flint import fmpq,fmpq_poly,fmpq_mat,nmod_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F205_multivariate_B_pencil_Krylov import closure
from F299_stock_268_oblique_crop_completion import merge,canonical
from F318_double_axis_crop_full_B_border_completion import put_exact
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F175_r45_independent_receiver_atlas import p
import json,time,sys

def ncols(Y,pr):
    return nmod_mat(Y.nrows(),Y.ncols(),[rational_mod(w,pr)for w in Y.entries()],pr)
def midentity(n,mod):
    M=nmod_mat(n,n,mod)
    for i in range(n):M[i,i]=1
    return M
def run(path,menu):
   t0=time.perf_counter();old=json.loads((p/path).read_text());q,T=get(old['stock']);assert old['fixed']==2 and old['exact_nullity'] is not None
   A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=[len(U[0])for U in (A,B,C)];pr=65521
   first=[next(i for i,w in enumerate(U)if w)for U in A];ids0=[(t,j,i)for t in range(n)for j,k in ( (0,a),(1,b))for i in range(k)if j or i!=first[t]]
   idsA=[(t,i)for t,j,i in ids0 if j==0];ia=[i for i,(t,j,k)in enumerate(ids0)if j==0];dx=len(ia)
   X0=fmpq_mat(old['variables'],len(old['exact_tangent']))
   for j,L in enumerate(old['exact_tangent']):
      for i,w in L:X0[i,j]=w
   X=rows(X0,ia)
   G=[]
   for i,j in product(range(q[1]),repeat=2):
      W=[[(-U[k//q[1]*q[1]+i]if k%q[1]==j else 0)for k in range(a)]for U in A]
      for t,p0 in enumerate(first):
         u=W[t][p0]/A[t][p0];W[t]=[w-u*v for w,v in zip(W[t],A[t],strict=True)]
      G.append([W[t][i]for t,i in idsA])
   H=fmpq_mat(G).transpose();J0=fmpq_mat([x+y for x,y in zip(H.tolist(),X.tolist(),strict=True)])
   I=pv(ncols(J0,pr));ix=[k-H.ncols()for k in I if k>=H.ncols()];assert len(ix)==old['excess_upper'] and len(I)==old['exact_nullity']
   O=fmpq_mat([[A[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))]);B0=fmpq_mat(B);goal=O*B0
   rows0=ys(O.transpose());M0=rows(O,rows0).inv();assert len(rows0)==n
   Omod=ncols(O,pr);Bmod=ncols(B0,pr);Mmod=ncols(M0,pr)
   dirs=[((i,),cols(X,[i]))for i in ix]
   if menu:
      dirs.extend(((i,j,w),cols(X,[i])+w*cols(X,[j]))for i,j in combinations(ix,2)for w in [-1,1])
   if menu>1:dirs.extend(((i,),cols(X,[i]))for i in range(X.ncols())if i not in ix)
   count=Counter();seen=set();R=[]
   def powers(B,M):
      for t in range(1,n+1):
         B=M*B;yield B
   def emit(L,N1,M,tag,K):
      char=M.charpoly();poles=[-1/a for a,m in char.roots()if a]
      det=fmpq_poly([(-1 if i%2 else 1)*char[n-i]for i in range(n+1)])
      assert det[0]==1
      # Search every possible regular t at which one B factor vanishes, by
      # the polynomial numerator implied by det(1+tM) times the inverse series.
      adj=[B0];E=B0
      for i in range(1,n):
         E=-M*E+det[i]*B0 if i<=det.degree()else -M*E
         adj.append(E)
         if not any(E.entries()) and i>=det.degree():break
      roots={};maxdeg=0
      for j in range(n):
         g=fmpq_poly()
         for i in range(b):
            pol=fmpq_poly([K0[j,i]for K0 in adj]);maxdeg=max(maxdeg,pol.degree())
            if pol:g=g.gcd(pol)if g else pol
            if g and g.degree()==0:break
         if g and g.degree()>0:
            for a0,m in g.roots():
               if det(a0):roots[a0]=j
      # Any new A coincidence also gives one of degree≤2 minors, unless
      # the entire pencil is projectively constant on that pair (none here).
      pair_roots=set()
      for i,j in combinations(range(n),2):
         F=[fmpq_poly([x,y])for x,y in zip(A[i],L[i],strict=True)]
         G=[fmpq_poly([x,y])for x,y in zip(A[j],L[j],strict=True)];c0=fmpq_poly()
         for u,v in combinations(range(a),2):
             z=F[u]*G[v]-F[v]*G[u]
             if z:c0=c0.gcd(z)if c0 else z
             if c0 and c0.degree()==0:break
         for z,m in c0.roots()if c0 else []:pair_roots.add(z)
      tests=[];best=n;archives=[]
      for t in sorted(set(poles)|set(roots)|pair_roots|{fmpq(1)}):
         U=O+t*N1;J=ys(U);U0=cols(U,J);I=ys(U0.transpose());V0=rows(U0,I).inv()*rows(goal,I)
         if U0*V0!=goal:tests.append([str(t),None,'pole without an exact solution']);continue
         L0=[[ [x+t*y for x,y in zip(A[g],L[g],strict=True)], V0.tolist()[j],C[g]]for j,g in enumerate(J)]
         Z,k=merge(L0);r=len(Z);tests.append([str(t),r,len(J)]);best=min(best,r);count['exact regular/pole specializations']+=1
         if r<n or t==1 and K and len(R)<3:
            file=f'6x8x2_m{r}_Q_F363-C-fixed-rational-line-{len(R)}-{len(archives)}.txt.gz';h0=put_exact(q,Z,file);archives.append([file,h0,r,str(t)])
      return dict(tag=tag,krylov_dim=K,max_adjugate_degree=maxdeg,poles=[str(t)for t in poles],Bzero_parameters={str(t):j for t,j in roots.items()},A_pair_parameters=[str(t)for t in sorted(pair_roots)],tests=tests,best=best,archives=archives,linear_A=[[str(x)for x in U]for U in L])
   for tag,dx0 in dirs:
      L=[[fmpq(0)]*a for _ in range(n)]
      for (t,i),w in zip(idsA,dx0.entries(),strict=True):L[t][i]=w
      F=next((x for W in L for x in W if x),None)
      if F is None:continue
      key=tuple(tuple(w/F for w in W)for W in L)
      if key in seen:continue
      seen.add(key);count['candidate projective tangents']+=1
      Nm=nmod_mat(a*c,n,pr)
      for g in range(n):
         for i,x in enumerate(L[g]):
            if x:
               for j,y in enumerate(C[g]):
                  if y:Nm[i*c+j,g]=rational_mod(x*y,pr)
      m=Mmod*nmod_mat(n,n,[Nm[i,j]for i in rows0 for j in range(n)],pr);em=Nm-Omod*m
      assert not any((em*Bmod).entries())
      X1=m*Bmod;ok=True
      for k in range(n):
         w=em*X1
         if any(w.entries()):ok=False;count[f'first obstruction order{k+2}']+=1;break
         X1=m*X1
      if not ok:continue
      N1=fmpq_mat([[L[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))])
      M=M0*rows(N1,rows0);E=N1-O*M;K=closure(B0,[M],[E])
      if K is None:count['mod-only pass']+=1;continue
      count['exact rational lines']+=1;K0=K.ncols()
      ans=emit(L,N1,M,tag,K0);R.append(ans);print({a:b for a,b in ans.items()if a!='linear_A'},time.perf_counter()-t0,flush=True)
      (p/f'F363-ORLY74-C-FIXED-EXACT-RATIONAL-PENCILS-menu{menu}.json').write_text(json.dumps(dict(records=R,counts=count,complement=ix,seconds=time.perf_counter()-t0),indent=2)+'\n')
   (p/f'F363-ORLY74-C-FIXED-EXACT-RATIONAL-PENCILS-menu{menu}.json').write_text(json.dumps(dict(records=R,counts=count,complement=ix,seconds=time.perf_counter()-t0,
      scope='Exact rational Krylov closure for the searched normalized A-parallel tangent lines at fixed C. Full characteristic-zero per-line singular and zero-factor rational specialization parameters. Finite tangent menu, no global rank exclusion.'),indent=2)+'\n')
   print('complete',count,'complement',ix,'seconds',time.perf_counter()-t0,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
