"""Install all three affine pure-C shifts by a small Schur-complement patch."""
from collections import Counter
from itertools import product
from flint import fmpq,fmpq_poly,fmpq_mat,fmpq_mpoly_ctx
from F353_orly74_nonlinear_arc_all_rational_endpoints import primitive
from F40_cross_group_rank_substitution import cols,rows,ys,null
from F258_stock_arithmetic_exact_beam import get
from F382_orly74_mixed_pole_first_saturation_jets import join,matdyad
from F205_multivariate_B_pencil_Krylov import closure
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def purec(path,raw):
  J=json.loads((p/path).read_text());q,T=get(J['source']);n=len(T);a,b,c=[len(U)for U in T[0]]
  assert [U[1]for U in T]==raw
  out=[]
  for R in J['arc_records']:
      V=[]
      for S in R['numerators']:
          z=fmpq_poly()
          for i,w in S:z[i]=fmpq(w)
          V.append(z)
      X=[]
      for g,U in enumerate(raw):
          P=V[n*a+g*b:n*a+(g+1)*b]
          k=next(i for i,w in enumerate(U)if w)
          assert P[k] and P[k](0)
          H=[u*U[k]/P[k]for u in P]
          assert all(h.degree()<=1 and h[0]==w for h,w in zip(H,U,strict=True))
          X.append([h[1]for h in H])
      out.append(X)
  return out
def run(a_chart,c_arcs):
 t0=time.perf_counter();J=json.loads((p/a_chart).read_text());q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=[len(U[0])for U in (A,B,C)]
 Z=purec(c_arcs,C);S=[[g for g,V in enumerate(U)if any(V)]for U in Z]
 print('disjoint C-shifts',S,flush=True)
 assert sum(map(len,S))==len(set(g for R in S for g in R))
 P0=matdyad(A,C);I=ys(P0.transpose())
 J0=sorted(set(range(a*c))-set(I));goal=P0*fmpq_mat(B)
 # The source A-only chart is bivariate with constant C.
 M=fmpq_mpoly_ctx.get(('x','y'))
 cv=lambda V:M.from_dict({(i,j):fmpq(w)for i,j,w in V})
 den=cv(J['denominator']);N=list(map(cv,J['numerators']));samples=[]
 old=None;H0=None;WR0=None
 for x,y in product([fmpq(0),fmpq(1,7),fmpq(-2,9)],repeat=2):
   if not den(x,y):continue
   D=den(x,y);A1=[[u(x,y)/D for u in N[g*a:(g+1)*a]]for g in range(n)]
   B1=fmpq_mat([[u(x,y)/D for u in N[n*a+g*b:n*a+(g+1)*b]]for g in range(n)])
   P=matdyad(A1,C);assert P*B1==goal
   U=rows(P,I)
   if not U.det():continue
   PI=U.inv();PJ=rows(P,J0)
   W=[];E=[];Q=[]
   for H,K in zip(Z,S,strict=True):
      Q0=matdyad([A1[g]for g in K],[H[g]for g in K]);L=PI*rows(Q0,I)
      W.append(L);E.append(rows(Q0,J0)-PJ*L);Q.append(Q0)
   F=[ [rows(W[j],S[i])for j in range(3)]for i in range(3)]
   if old is None:old=[W,E,F]
   sameW=[u==v for u,v in zip(W,old[0],strict=True)];sameE=[u==v for u,v in zip(E,old[1],strict=True)]
   rk=[[X.rank()for X in L]for L in F]
   local=[rows(B1,K)for K in S];n0=sum(map(len,S));EE=[];MM=[]
   for j in range(3):
      k0=sum(len(U)for U in S[:j]);D0=fmpq_mat(len(J0),n0);D1=fmpq_mat(n0,n0)
      G=0
      for i,L0 in enumerate(S):
         K=F[i][j]
         for u,v in product(range(len(L0)),range(len(S[j]))):D1[G+u,k0+v]=K[u,v]
         G+=len(L0)
      for u,v in product(range(len(J0)),range(len(S[j]))):D0[u,k0+v]=E[j][u,v]
      EE.append(D0);MM.append(D1)
   Bases=fmpq_mat([U for L in local for U in L.tolist()])
   H=closure(Bases,MM,EE)
   data=dict(x=str(x),y=str(y),ranks=rk,first_E=[U.rank()for U in E],W_constant_to_center=sameW,E_constant_to_center=sameE,
         exact_Krylov_dimension=None if H is None else H.ncols())
   if H is not None:
      if H0 is None:H0=H
      data['H_same_center']=not any((null(H0.transpose()).transpose()*H).entries())
      S0=[list(range(sum(map(len,S[:i])),sum(map(len,S[:i+1]))))for i in range(3)]
      WR=[Gw*rows(H0,i)for Gw,i in zip(W,S0,strict=True)]
      if WR0 is None:WR0=WR
      data['transport_H_constant']=[a==b for a,b in zip(WR,WR0,strict=True)]
      data['center_H_new_row_proofs']=[not any((e*rows(H0,i)).entries())for e,i in zip(E,S0,strict=True)]
      data['H_center_coordinate_sparsity']=sum(bool(w) for w in H0.entries())
   if H is None:
      data['individual_dimensions']=[0 if (h:=closure(Bases,[m],[e])) is None else h.ncols()for m,e in zip(MM,EE,strict=True)]
   samples.append(data);print(data,time.perf_counter()-t0,flush=True)
 dest=p/f'F385-ORLY74-SCHUR-PURE-C-SHIFT-SCOUT-{J["pair"][0]}-{J["pair"][1]}.json'
 dest.write_text(json.dumps(dict(source=a_chart,c_arcs=c_arcs,disjoint_C_control_sets=S,sampled_exact=samples,scope='Exact rational joint-C Krylov test at nine named points of the exact fixed-C A chart only, not a polynomial joint chart.'),indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
