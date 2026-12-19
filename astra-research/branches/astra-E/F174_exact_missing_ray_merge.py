"""One fixed side, one omitted coordinate: exact shared missing-ray arrangement for parent crops."""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict,Counter
import json,time,sys
from flint import fmpq_mat,fmpq
from sympy import symbols,groebner,Rational,expand,Poly
from F123_r45_exact_singleton_atlas import spaces
from F120_exact_singleton_kill_cover import pair,matrix
from F172_nine_columns_cropped_parents import rot
from F86_compile_five_stock_sources import exported
from F40_cross_group_rank_substitution import cols,rows,sha,rankfactor,null
from F124_modular_pencil_price_floor import rowbasis,linear
from F155_r6_shared_missing_ray import make_solution
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from five_cut_transport import ROOT
p=Path(__file__).parent

def equations(M,w):
 d=w.nrows();k=len(M);hw=[V*w for V in M];k0=hw[0].nrows();q=[];complete=True
 for i in range(k0):
    a0=[U[i,0]for U in hw];j=next((k for k,t in enumerate(a0)if t),None)
    if j is None:continue
    V=M[j]/a0[j];L=[M[b]-a0[b]*V for b in range(len(M))if b!=j];X=symbols('x:'+str(len(L)))
    N=[[Rational(str(V[u,v]))+sum(Rational(str(B[u,v]))*x for B,x in zip(L,X,strict=True))for v in range(V.ncols())]for u in range(V.nrows())]
    polys={expand(N[i0][j0]*N[i1][j1]-N[i0][j1]*N[i1][j0])for i0,i1 in combinations(range(V.nrows()),2)for j0,j1 in combinations(range(V.ncols()),2)}-{0};pp=sorted(polys,key=str)
    if any(not t.free_symbols for t in polys):continue
    G=groebner(pp,*X,domain='QQ')if X else None;eq=[g.as_expr()for g in G.polys]if G is not None else []
    if eq and str(eq[0])=='1':continue
    E1=[eq]
    if eq and not all(Poly(z,*X).total_degree()==1 for z in eq):
        if len(X)==1:
          R=Poly(eq[0],*X,domain='QQ');E1=[[X[0]-q]for q in R.ground_roots()]
        else:complete=False;continue
    for eq in E1:
     A=C([[z.coeff(x)for x in X]for z in eq])if eq else fmpq_mat(0,len(X));B=C([[-z.subs(dict.fromkeys(X,0))]for z in eq])if eq else fmpq_mat(0,1)
     K=null(A);x=make_solution(A,B);assert x is not None
     F0=fmpq_mat([L[k].tolist()[i]for k in range(len(X))]) if X else fmpq_mat(0,d);s0=fmpq_mat([V.tolist()[i]])+x.transpose()*F0;F=K.transpose()*F0
     assert (s0*w)[0,0]==1 and not any((F*w).entries());C0=null(F).transpose();d0=C0*s0.transpose()
     q.append((C0,d0,1+K.ncols()-F.rank()))
 return q,complete
def merge(A,b,C,d):
 M=fmpq_mat([a+b for a,b in zip(A.tolist()+C.tolist(),b.tolist()+d.tolist(),strict=True)]);U,r=M.rref()
 if U[r-1,U.ncols()-1] and not any(U[r-1,j]for j in range(U.ncols()-1)):return None
 return tuple(tuple(v)for v in U.tolist()[:r])
def run():
 r=9;d=r+1;t0=time.perf_counter();root=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'
 R0=[];best=63
 for f in [root/'ZT'/'3x3x10_m69_ZT.json',root/'Z'/'3x3x10_m71_Z.json',root/'ZT'/'3x3x10_m71_ZT.json',root/'ZT'/'3x3x10_m72_ZT.json']:
   q,V=exported(f);R=[]
   for w,U in V:
      F0=[fmpq_mat(q[j],q[(j+1)%3])for j in range(3)]
      for j,Z in enumerate(U):
         for a,b in Z:F0[j][a//F0[j].ncols(),a%F0[j].ncols()]=fmpq(str(w*b if j==0 else b))
      R.append(tuple(F0))
   A=rot(q,R,(3,3,d));assert check_q((3,3,d),A);S=[next(x for x in U[0].entries()if x)for U in A];N=defaultdict(list)
   for i,z in enumerate(A):N[tuple(x/S[i] for x in z[0].entries())].append(i)
   G0=list(N.values());idx=[i for i,G in enumerate(G0)if len(G)==1];T=[G0[i][0]for i in idx];NG=[G for G in G0 if len(G)>1];ig=[i for i,G in enumerate(G0)if len(G)>1]
   L,X,LB=spaces([A[k][1]for k in T],d,d-r);Q0,Y,RB=spaces([A[k][2].transpose()for k in T],d,d-r)
   J=[];tested=0;t=time.perf_counter();summary=[]
   for i,x in enumerate(X):
    for j,y in enumerate(Y):
      if (y.transpose()*x).rank()<r:continue
      mask=LB[i]|RB[j]
      if len(T)-mask.bit_count()>best:continue
      if x.ncols()==y.ncols()==r:
         u,v=pair(x,y,r);R=[M.rank()for M in matrix(A,u,v,G0,S)]
         J.append(dict(left=i,right=j,ambient=[r,r],rank=sum(R),lower=sum(R),gauge=sha(fmpq_mat([v0+v1 for v0,v1 in zip(u.tolist(),null(v).tolist(),strict=True)]))))
         if sum(R)<best:best=sum(R)
         continue
      if x.ncols()==y.ncols()==d:
         u,v=pair(x,y,r);R=[M.rank()for M in matrix(A,u,v,G0,S)];J.append(dict(left=i,right=j,ambient=[d,d],rank=sum(R),lower=len(T)-mask.bit_count(),lower_unsolved=True,gauge=sha(fmpq_mat([v0+v1 for v0,v1 in zip(u.tolist(),null(v).tolist(),strict=True)]))))
         continue
      side=x.ncols()==r;w=null(x.transpose()*y if side else y.transpose()*x);assert w.ncols()==1;V0=[];ambient=[];allcomplete=True
      for G in NG:
         if side:
            P=[S[k]*(A[k][1]*x) for k in G];T=[A[k][2].transpose()*y for k in G]
         else:
            P=[S[k]*(y.transpose()*A[k][2]) for k in G];T=[A[k][1]*x for k in G]
         B0=rowbasis(fmpq_mat([U.entries()for U in P]).transpose());G=linear(T,B0);D0=rowbasis(fmpq_mat([M.entries()for M in G])) if G else fmpq_mat(0,0);d0=(y if side else x).ncols()
         K=[fmpq_mat([list(l[k:k+d0])for k in range(0,len(l),d0)])for l in D0.tolist()];ambient.append(len(K));S0,complete=equations(K,w)if K else ([],True);V0.append(S0);allcomplete &=complete
      V=[tuple(tuple(z)for z in (w.transpose().tolist()[0]+[fmpq(1)],))];seen=set(V);big=[z for U in V0 for z in U];loc=10**100;att=None
      for J0 in V:
        F=fmpq_mat([list(x)for x in J0]);A0=cols(F,list(range(d)));b0=cols(F,[d]);v0=make_solution(A0,b0);assert v0 is not None
        x0=x if side else x*null(v0.transpose());y0=y*null(v0.transpose())if side else y;U0,V1=pair(x0,y0,r);K=[z.rank()for z in matrix(A,U0,V1,G0,S)];p0=sum(K)
        if p0<loc:loc=p0;att=(U0,V1,K)
        for B,C0,_ in big:
          out=merge(A0,b0,B,C0)
          if out is not None and out not in seen:seen.add(out);V.append(out)
      M,NN,rank=att;F=fmpq_mat([a+b for a,b in zip(M.tolist(),null(NN).tolist(),strict=True)]);tested+=1
      J.append(dict(left=i,right=j,ambient=[x.ncols(),y.ncols()],rank=loc,lower=loc if allcomplete else len(T)-mask.bit_count(),complete_one_fixed_side=allcomplete,arrangements=len(V),ranks=rank,gauge=sha(F)))
      if loc<best:
        best=loc;assert check_q((3,3,9),[(U[0],U[1]*M,NN*U[2])for U in A]);print('improved',best,f.name,i,j,flush=True)
   O=dict(source=str(f.relative_to(root)),parent_terms=len(A),group_sizes=list(map(len,G0)),ambient_pairs=len(J),best=min(z['rank']for z in J),conditional_lower=min(z['lower']for z in J),tested_onefixed=tested,results=J,seconds=time.perf_counter()-t)
   R0.append(O);print({k:v if k!='results'else len(v)for k,v in O.items()},flush=True)
 (p/'F174-3x3x9-EXACT-MISSING-RAY-MERGE.json').write_text(json.dumps(dict(records=R0,best=best,seconds=time.perf_counter()-t0,scope='Completeness fixed singleton saturation mask, same initial common-A grouping per exact stock 3x3x10 parent, any paired crop to9 when one ambient side fixed and the normalized rank-one pencil charts are affine or rational univariate. Both-free and higher-dimensional algebraic residuals explicitly not closed.'),indent=2)+chr(10))
if __name__=='__main__':run()
