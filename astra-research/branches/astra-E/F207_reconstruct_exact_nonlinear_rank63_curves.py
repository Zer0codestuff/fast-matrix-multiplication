"""Reconstruct selected exact rational B/C curves in a fixed-A rank-63 tangent chart."""
from itertools import product
from collections import defaultdict,Counter
from pathlib import Path
from fractions import Fraction
import json,time,sys
from flint import nmod_mat,fmpq_mat,fmpq_poly,fmpq
from F199_fixed_A_higher_order_lift import prepare
from F193_nine_column_exact_tangent_lift import jac_columns,rr
from F197_rank_two_line_mixed_group_census import cols0
from F40_cross_group_rank_substitution import cols,rows,ys
from F68_block_channel_transfer_scout import check_q
from F176_full_tensor_nine_columns_cross_group import unpack
from F04_materialize_grouped_outer import put
from compose_E20_exact_rectangular import pack
from F175_r45_independent_receiver_atlas import p

def pv(M):
    R,r=M.rref();return [next(j for j in range(R.ncols())if R[i,j])for i in range(r)]
def rows0(A,I,p):return cols0(A.transpose(),I,p).transpose()
def rational_mod(w,p):return int(w.numerator)*pow(int(w.denominator),-1,p)%p
def exact_poly_sparse(T,B,C,q,D):
    A=[[(i,x)for i,x in enumerate(U[0].entries())if x]for U in T];n=list(q)
    db=n[1]*n[2];dc=n[2]*n[0];L=defaultdict(fmpq_poly)
    for g,W in enumerate(A):
       P=[(i,x)for i,x in enumerate(B[g])if x];Q=[(i,x)for i,x in enumerate(C[g])if x]
       for (i,x),(j,y),(k,z) in product(W,P,Q):L[(i*db+j)*dc+k]+=x*y*z
    G={k:v for k,v in L.items()if v}
    goal={(i*n[1]+j)*db*dc+(j*n[2]+k)*dc+k*n[0]+i:D*D for i,j,k in product(*map(range,n))}
    return set(G)==set(goal)and all(G[k]==goal[k]for k in G)

def try_reconstruct(S,prime,max_p,max_q):
    n=len(S[0]);N=len(S)-1
    # Common low-degree denominator. Expected degree(rat numerator) small. Filter
    # many equations out of full coordinate population, then check every equation.
    idx=sorted(range(n),key=lambda j:-sum(1 for L in S[1:]if L[j]))[:128]
    for b in range(0,max_q+1):
       for a in range(1,max_p+1):
          if N-a<b+2:continue
          if b:
             A=[];B=[]
             for k in range(a+1,N+1):
                for i in idx:
                   R=[S[k-j][i]for j in range(1,b+1)]
                   if any(R)or S[k][i]:A.append(R);B.append(-S[k][i]%prime)
             if not A:continue
             M=nmod_mat(A,prime);Q=nmod_mat([[x]for x in B],prime)
             C=nmod_mat([x+[y]for x,y in zip(A,B,strict=True)],prime);R,r=C.rref()
             J=[next(k for k in range(C.ncols())if R[j,k])for j in range(r)]
             if b in J:continue
             U=[0]*b
             for j,k in enumerate(J):U[k]=int(R[j,b])
             coeff=[1]+U
          else:coeff=[1]
          if any(sum(coeff[j]*S[k-j][i]for j in range(len(coeff)))%prime for k in range(a+1,N+1)for i in range(n)):continue
          try:
             den=fmpq_poly([fmpq(str(rr(x,prime)))for x in coeff])
             F=[[rr(sum(coeff[j]*S[k-j][i]for j in range(min(k,b)+1))%prime,prime)for k in range(a+1)]for i in range(n)]
          except ValueError:continue
          return den,[fmpq_poly([fmpq(str(x))for x in z])for z in F]
    return None

def rank_endpoints(T,q,D,B,C):
   da,db,dc=[q[j]*q[(j+1)%3]for j in range(3)];n=len(T);A=[W[0].entries()for W in T]
   T0=fmpq_mat([[A[g][i]*T[g][1].entries()[j]for g in range(n)]for i,j in product(range(da),range(db))])
   Q=T0*fmpq_mat([W[2].entries()for W in T]);S=set(t for t,w in D.roots())
   for v in B+C:
     P=fmpq_poly()
     for x in v:
        if x:P=P.gcd(x)if P else x
     if P and P.degree()>0:S.update(t for t,w in P.roots())
   out=[]
   for t in sorted(S):
      B1=[]
      for v in B:
         P=fmpq_poly()
         for x in v:
            if x:P=P.gcd(x)if P else x
         B1.append([(x//P)(t)if P else 0 for x in v])
      U=fmpq_mat([[A[g][i]*B1[g][j]for g in range(n)]for i,j in product(range(da),range(db))])
      ig=ys(U);V=cols(U,ig);ii=ys(V.transpose());W=rows(V,ii).inv()*rows(Q,ii)
      if V*W!=Q:
         out.append(dict(parameter=str(t),feasible=False,dyad_rank=len(ig)));continue
      R=[]
      for j,g in enumerate(ig):
         C0=W.tolist()[j]
         if any(C0):
           R.append((Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(X)if w}for X in [A[g],B1[g],C0])))
      t0,D0=pack(q,R);assert check_q(t0,unpack(t0,D0))
      a=dict(parameter=str(t),feasible=True,dyad_rank=len(ig),rank=len(D0))
      if len(D0)<63:
         name=f'3x3x9_m{len(D0)}_Q_F207-nonlinear-curve.txt.gz';a['archive']=name;a['sha']=put(p/name,t0,len(D0),iter(D0));print('physical',a,flush=True)
      out.append(a)
   return out

def run(path,prime,N):
    t0=time.perf_counter();J,T,d,I,VV,S,gg=prepare(path,prime);q=tuple(J['shape']);A,B,C=d;n=len(T);off=B+C
    v,JC=jac_columns(q,T);J0=[JC[i]for i in I];NN=len(J0)
    L=nmod_mat(v,NN,prime)
    for j,U in enumerate(J0):
       for i,x in U:L[i,j]=rational_mod(x,prime)
    u=pv(L);V=cols0(L,u,prime);r=pv(V.transpose());assert len(u)==len(r)==NN-VV.ncols()
    inv=rows0(V,r,prime).inv();del L,V
    print('right inverse built',len(u),time.perf_counter()-t0,flush=True)
    As=[[(i,rational_mod(x,prime))for i,x in enumerate(W[0].entries())if x]for W in T];base=[rational_mod(x,prime)for W in T for P in W[1:]for x in P.entries()]
    def mk(U):
      return [(
          [(i,x)for i,x in enumerate(U[g*off:g*off+B])if x],
          [(i,x)for i,x in enumerate(U[g*off+B:(g+1)*off])if x]) for g in range(n)]
    D=[]
    for j in S:
      s1=[rational_mod(x,prime)for x in cols(VV,[j]).entries()];Seq=[base,s1];F=[None,mk(s1)];ob=None
      for k in range(2,N+1):
         W=defaultdict(int)
         for a in range(1,k):
            for g,A0 in enumerate(As):
               for (x,u0),(y,v0),(z,w0) in product(A0,F[a][g][0],F[k-a][g][1]):
                  W[(x*B+y)*C+z]-=u0*v0*w0
         x=[0]*NN;sol=inv*nmod_mat(len(r),1,[W.get(i,0)%prime for i in r],prime)
         for t,h in enumerate(u):x[h]=int(sol[t,0])
         Z=defaultdict(int)
         for i,w in enumerate(x):
            if w:
               for h,b in J0[i]:Z[h]+=w*rational_mod(b,prime)
         if any((Z[i]-W[i])%prime for i in set(Z)|set(W)):
            ob=k;break
         Seq.append(x);F.append(mk(x))
      rec=dict(tangent_id=j,formal_order=len(Seq)-1,first_modular_failure=ob)
      if not ob:
         D0=try_reconstruct(Seq,prime,8,8)
         if D0:
            den,V0=D0;B0=[V0[g*off:g*off+B]for g in range(n)];C0=[V0[g*off+B:(g+1)*off]for g in range(n)]
            rec['families_verified']=exact_poly_sparse(T,B0,C0,q,den)
            if rec['families_verified']:
               rec.update(denominator=[str(x)for x in den.coeffs()],B=[[[i,str(w)]for i,w in enumerate(X.coeffs())if w]for X in V0],endpoint_scan=rank_endpoints(T,q,den,B0,C0))
      D.append(rec);print({k:v if k!='B'else len(v)for k,v in rec.items()},time.perf_counter()-t0,flush=True)
      (p/f'F207-EXACT-NONLINEAR-CURVES-{Path(path).stem}-{prime}.json').write_text(json.dumps(dict(records=D,source=J['source'],prime=prime,seconds=time.perf_counter()-t0,scope='Selected fixed-A gauge-normalized formal lines by modular continuation. Where reconstructed, every rational polynomial tensor coefficient is exact. A failure at a chosen gauge-normalized one-coordinate line does not exclude other multi-coordinate arcs. Endpoint scan only B/C individual zeros or shared poles.'),indent=2)+chr(10))
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 65521,int(sys.argv[3])if len(sys.argv)>3 else 14)
