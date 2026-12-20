"""Hensel lift in a fixed-C Orly74 chart, then exact coordinate-wise rational reconstruction."""
from collections import defaultdict,Counter
from itertools import product
from flint import nmod_mat,fmpq_poly,fmpq
from F258_stock_arithmetic_exact_beam import get
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv
from F253_pair_split_coordinate_pade import per_coordinate
from F175_r45_independent_receiver_atlas import p
import json,time,sys

def run(tangent,lines,quadratic,pr,depth,cap):
  t0=time.perf_counter();J=json.loads((p/tangent).read_text());K=json.loads((p/lines).read_text());L=json.loads((p/quadratic).read_text());assert L['exact_quadratic_lifts']==len(K['complement'])*(len(K['complement'])+1)//2
  q,T=get(J['stock']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=[len(U[0])for U in (A,B,C)];ab=a*c
  first=[next(i for i,w in enumerate(U)if w)for U in A];ids0=[(t,j,i)for t in range(n)for j,k in ((0,a),(1,b))for i in range(k)if j or i!=first[t]]
  idsA=[(t,i)for t,j,i in ids0 if j==0];ia=[i for i,(t,j,k)in enumerate(ids0)if j==0];d=len(idsA);dx=len(K['complement'])
  T0=[[rational_mod(w,pr)for w in V]for V in C];A0=[[rational_mod(w,pr)for w in V]for V in A]
  P=nmod_mat(ab,n,[(A0[g][i]*T0[g][j])%pr for i,j in product(range(a),range(c))for g in range(n)],pr)
  I=pv(P.transpose());assert len(I)==n;I0=sorted(set(range(ab))-set(I))
  def rows0(U,R):return nmod_mat(len(R),U.ncols(),[U[i,j]for i in R for j in range(U.ncols())],pr)
  PI=rows0(P,I).inv();P0=rows0(P,I0)
  V0=nmod_mat(n,b,[rational_mod(w,pr)for V in B for w in V],pr)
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
              w=V0[g,k]
              if w:Diff[j*b+k,e]=u*w
  ir=L['chosen_rhs_pivots'];ic=L['chosen_linear_pivots']
  D0=nmod_mat(Diff.nrows(),len(ic),[Diff[i,j]for i in range(Diff.nrows())for j in ic],pr);W0=rows0(D0,ir).inv()
  def Evec(Q):
     X=rows0(Q,I0)-P0*(PI*rows0(Q,I))
     return nmod_mat(len(I0)*b,1,X.entries(),pr)
  def lift(x):
     W=nmod_mat(n,a,pr)
     for (i,j),w in zip(idsA,x,strict=True):
        if w:W[i,j]=w
     N=nmod_mat(ab,n,pr)
     for (g,i),w in zip(idsA,x,strict=True):
        if w:
           for j,z in enumerate(T0[g]):
              if z:N[i*c+j,g]=w*z%pr
     return N,W
  R=[]
  for ix in [i for i in K['complement']if [i] not in [w['tag']for w in K['records']] or cap<0][:abs(cap)]:
     Tm={i:rational_mod(fmpq(w),pr)for i,w in J['exact_tangent'][ix]};v=[Tm.get(i,0)for i in ia]
     P1,U1=lift(v);B1=-PI*rows0(P1*V0,I);assert P*B1+P1*V0==nmod_mat(ab,b,pr)
     NS=[P,P1];BS=[V0,B1];S=[[x for U in A0 for x in U]+list(map(int,V0.entries())),list(map(int,U1.entries()))+list(map(int,B1.entries()))]
     for k in range(2,depth+1):
        RHS=-sum((NS[j]*BS[k-j]for j in range(1,k)),nmod_mat(ab,b,pr))
        rhs=Evec(RHS);x=W0*rows0(rhs,ir)
        if D0*x!=rhs:break
        Y=[0]*d
        for j,w in zip(ic,x.entries(),strict=True):Y[j]=int(w)
        Nk,Uk=lift(Y);Bk=PI*rows0(RHS-Nk*V0,I)
        assert P*Bk+Nk*V0==RHS
        NS.append(Nk);BS.append(Bk);S.append(list(map(int,Uk.entries()))+list(map(int,Bk.entries())))
     rec=dict(tag=ix,formal_order=len(S)-1)
     print('formal order',ix,len(S)-1,time.perf_counter()-t0,flush=True)
     if len(S)>20:
        Q,info=per_coordinate(S,pr,min((len(S)-5)//2,14),min((len(S)-5)//2,14));rec['pade']=info
        if Q:
           den,U=Q;A1=[[(i,w)for i,w in enumerate(U[g*a:(g+1)*a])if w]for g in range(n)]
           B1=[[(i,w)for i,w in enumerate(U[n*a+g*b:n*a+(g+1)*b])if w]for g in range(n)]
           C1=[[(i,w)for i,w in enumerate(U)if w]for U in C];Y=defaultdict(fmpq_poly)
           for a0,b0,c0 in zip(A1,B1,C1,strict=True):
              for (i,u),(j,v),(k,w)in product(a0,b0,c0):Y[i,j,k]+=u*v*w
           rhs={(i*q[1]+j,j*q[2]+k,k*q[0]+i):den*den for i,j,k in product(*map(range,q))}
           rec['exact']={i:w for i,w in Y.items()if w}==rhs
           if rec['exact']:rec.update(denominator=[str(w)for w in den.coeffs()],numerators=[[[i,str(w)]for i,w in enumerate(V.coeffs())if w]for V in U])
     R.append(rec);print({a:b if a!='numerators'else len(b)for a,b in rec.items()},time.perf_counter()-t0,flush=True)
     (p/f'F365-ORLY74-FIXED-C-NONLINEAR-RATIONAL-ARCS-k{depth}-p{pr}.json').write_text(json.dumps(dict(source=J['stock'],arc_records=R,seconds=time.perf_counter()-t0,scope='Implicit chart with only the chosen transverse coordinate affine-linear and the other free coordinates fixed. Exact numerator replay required for any rational path; modular truncation alone is not a claim of rationality or smoothness.'),separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6]))
