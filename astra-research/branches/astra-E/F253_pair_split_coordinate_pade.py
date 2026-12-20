"""Continue splitting arcs allowing the previous coefficient's full tangent-kernel correction."""
from collections import defaultdict,Counter
from itertools import product,combinations
from pathlib import Path
from array import array
import json,time,sys
from flint import nmod_mat,fmpq_poly,fmpq
from F243_pair_splitting_branch_arc_scout import prepare
from F207_reconstruct_exact_nonlinear_rank63_curves import try_reconstruct,rational_mod,rows0,cols0,pv,exact_poly_sparse
from F175_r45_independent_receiver_atlas import p

def per_coordinate(Seq,prime,max_q=10,max_p=12):
    from F193_nine_column_exact_tangent_lift import rr
    N=len(Seq)-1;n=len(Seq[0]);Q={}
    W=[]
    for i in range(n):
       s=tuple(x[i]for x in Seq)
       if s in Q:W.append(Q[s]);continue
       if not any(s):q=fmpq_poly([1]);p=fmpq_poly();Q[s]=p,q;W.append((p,q));continue
       wp=None
       for b in range(max_q+1):
          for a in range(max_p+1):
             if N-a<b+2:continue
             if b:
                M=nmod_mat([[s[k-j]for j in range(1,b+1)]+[(-s[k])%prime]for k in range(max(a+1,b),N+1)],prime)
                A,d=M.rref();J0=[next(j for j in range(b+1)if A[i,j])for i in range(d)]
                if b in J0 or d<b:continue
                q=[1]+[int(A[j,b])for j in range(b)]
             else:q=[1]
             if any(sum(q[j]*s[k-j]for j in range(min(k,b)+1))%prime for k in range(a+1,N+1)):continue
             try:
                qp=fmpq_poly([fmpq(str(rr(x,prime)))for x in q])
                pp=fmpq_poly([fmpq(str(rr(sum(q[j]*s[k-j]for j in range(min(k,b)+1))%prime,prime)))for k in range(a+1)])
             except ValueError:continue
             g=pp.gcd(qp)
             wp=pp//g,qp//g;break
          if wp is not None:break
       if wp is None:return None,dict(failed_scalar=i,distinct_tracks=len(Q),active_series=sum(bool(x)for x in s))
       Q[s]=wp;W.append(wp)
    U=fmpq_poly([1])
    for p,q in set((tuple(p.coeffs()),tuple(q.coeffs()))for p,q in W):
       q=fmpq_poly(list(q));U=U*q//U.gcd(q)
    U/=U[0]
    return (U,[g*(U//q)for g,q in W]),dict(distinct_tracks=len(Q),max_den=max(q.degree()for p,q in W),common_den=U.degree())
def run(lift,prime,N,cap):
  tt=time.perf_counter();J,q,T,d,G,ig,Sc,base,H,V,JC,size=prepare(lift,prime);A,B,C=d;n=len(T);n0=sum(d);off=B+C;NN=len(JC);Z0=[0,A,A+B]
  R=p/'F243-C411-FULL-A-RIGHT-INVERSE-65521.bin';S=json.loads(R.with_suffix('.json').read_text());u_piv=S['cols'];r=S['rows'];D0=array('H')
  with R.open('rb') as f:D0.fromfile(f,len(u_piv)**2)
  inv=nmod_mat(len(u_piv),len(u_piv),D0.tolist(),prime);del D0
  mod=lambda q:rational_mod(q,prime)
  JJ=[[(i,mod(x))for i,x in U if mod(x)]for U in JC]
  def project(Q):
     a=inv*nmod_mat(len(r),1,[Q.get(i,0)%prime for i in r],prime)
     C=defaultdict(int,Q)
     for i,w in enumerate(a.entries()):
        j=int(w)
        if j:
           for k,b in JJ[u_piv[i]]:C[k]-=j*b
     return {k:x%prime for k,x in C.items()if x%prime},a
  def mk(U):
     S0=lambda a:[(i,x)for i,x in enumerate(a)if x]
     return [(S0(U[g*A:(g+1)*A]),S0(U[size+g*off:size+g*off+B]),S0(U[size+g*off+B:size+(g+1)*off])) for g in range(n)]
  def qua(X,Y):
     W=defaultdict(int)
     for i in range(n):
        for a,b in combinations(range(3),2):
           c=3-a-b;O=list(Y[i]);O[c]=X[i][c]
           for (u,p0),(v,q0),(w,r0) in product(*O):W[(u*B+v)*C+w]+=p0*q0*r0
     return W
  def pol(T,b,c):
     Q=defaultdict(int)
     for g in range(n):
        for i,j in combinations(range(3),2):
           k=3-i-j
           for V,W in [(b,c),(c,b)]:
             U=list(T[g]);U[i]=V[g][i];U[j]=W[g][j]
             for (a,u),(b0,v),(c0,w) in product(*U):Q[(a*B+b0)*C+c0]+=u*v*w
     return Q
  def rhs(F,k):
     W=defaultdict(int)
     for i in range(k):
        for j in range(k-i+1):
           h=k-i-j
           if j>=k or h>=k:continue
           for g in range(n):
              for (x,a),(y,b),(z,c) in product(F[i][g][0],F[j][g][1],F[h][g][2]):W[(x*B+y)*C+z]-=a*b*c
     return W
  # The 222 global and individual scaling gauges act on the full scheme.
  # Their polar maps vanish modulo J; the surviving 65 tangent representatives suffice.
  raw=[[[(i,mod(w))for i,w in enumerate(V0.entries())if w]for V0 in U]for U in T];L=[]
  for j,d0 in enumerate(q):
     for i,k in product(range(d0),repeat=2):
        Q={}
        for g,T0 in enumerate(raw):
           a=(j-1)%3;m=q[(j+1)%3]
           for u,w in T0[j]:
              if u//m==k:Q[g*n0+Z0[j]+i*m+u%m]=w
           for u,w in T0[a]:
              if u%d0==i:Q[g*n0+Z0[a]+u//d0*d0+k]=-w
        L.append(Q)
  for g,R in enumerate(raw):
     for j in range(2):L.append({**{g*n0+Z0[j]+i:w for i,w in R[j]},**{g*n0+Z0[2]+i:-w for i,w in R[2]}})
  M0=[{i:mod(fmpq(w))for i,w in U}for U in J['tangent']];Z=nmod_mat(n*n0,len(L)+len(M0),[a.get(i,0)%prime for i in range(n*n0)for a in L+M0],prime)
  I=pv(Z);kappa=[i-len(L)for i in I if i>=len(L)];assert len(kappa)==65
  def trans(U):return [U.get(i*n0+j,0)for i in range(n)for j in range(A)]+[U.get(i*n0+A+j,0)for i in range(n)for j in range(off)]
  K=[trans(M0[i])for i in kappa];V0=[mod(x)for x in base];f0=mk(V0)
  W=[]
  for tag in range(cap):
    U=H(tag);v0=[mod(w)for w in U];f1=mk(v0);SS=[V0,v0];F=[f0,f1]
    T0=[pol(f0,f1,mk(X))for X in K];Q0=[project(x)[0]for x in T0]
    M=nmod_mat(V,len(Q0),[x.get(i,0)for i in range(V)for x in Q0],prime)
    I0=pv(M);X0=cols0(M,I0,prime);R0=pv(X0.transpose());assert len(I0)==len(R0)
    inv0=rows0(X0,R0,prime).inv();bad=None;corr=[]
    for j in range(2,N+1):
       q0=rhs(F,j);U0,z=project(q0)
       if U0:
          if j==2:
             bad=j;break
          L0=inv0*nmod_mat(len(R0),1,[U0.get(i,0)for i in R0],prime);R1=X0*L0
          if any(int(R1[i,0])!=U0.get(i,0)for i in range(V)):
             bad=j;break
          a=SS[-1][:]
          for i,w in zip(I0,[int(x)for x in L0.entries()],strict=True):
             if not w:continue
             for k,x in enumerate(K[i]):a[k]=(a[k]+w*x)%prime
          SS[-1]=a;F[-1]=mk(a);q0=rhs(F,j);U0,z=project(q0);assert not U0
          corr.append(j)
       a=[0]*NN
       for i,h in enumerate(u_piv):a[h]=int(z[i,0])
       SS.append(a);F.append(mk(a))
    rec=dict(probe=tag,correction_rank=len(I0),extra_corrected_orders=corr,formal_order=len(SS)-1,first_failure=bad)
    if bad is None:
       R,counts=per_coordinate(SS,prime);rec["coordinate_reconstruction"]=counts
       if R:
          D0,Z=R
          # A, B and C all vary, so replay a grouped polynomial identity of total third degree.
          U0=mk(Z);F0=defaultdict(fmpq_poly)
          for g,(X,Y,Z0) in enumerate(U0):
             for (a,u0),(b,v0),(c,w0) in product(X,Y,Z0):F0[(a*B+b)*C+c]+=u0*v0*w0
          want={((i*q[1]+j)*B+j*q[2]+k)*C+k*q[0]+i:D0**3 for i,j,k in product(*map(range,q))}
          exact={a:w for a,w in F0.items()if w}==want;rec['exact']=exact
          if exact:
             assert [a[1]-D0[1]*a[0]for a in Z]==U
             rec.update(denominator=[str(w)for w in D0.coeffs()],numerators=[[[i,str(w)]for i,w in enumerate(Y.coeffs())if w]for Y in Z])
    W.append(rec);print({a:b if a!='numerators'else len(b)for a,b in rec.items()},time.perf_counter()-tt,flush=True)
    (p/'F253-PAIR-SPLITTING-PER-COORDINATE-RATIONAL-RECONSTRUCTION.json').write_text(json.dumps(dict(records=W,source=J['source'],prime=prime,seconds=time.perf_counter()-tt,scope='At each step allowed all preceding-coefficient tangent corrections modulo true ambient gauges. Finite branch fixed once one solution is chosen; higher-order failure not a uniform obstruction. True rational curves only after exact polynomial replay.'),separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 65521,int(sys.argv[3])if len(sys.argv)>3 else 13,int(sys.argv[4])if len(sys.argv)>4 else 3)
