"""Exact collision finite parts, then rank-optimal regrouping at each common factor."""
from collections import defaultdict,Counter
from itertools import product
from flint import fmpq,fmpq_poly,fmpq_mpoly_ctx,fmpq_mat
from F40_cross_group_rank_substitution import cols,rows,ys,rankfactor
from F386_orly74_exact_five_parameter_schur_proof import mul,bareiss
from F389_orly74_five_chart_affine_deletion import eye
from F299_stock_268_oblique_crop_completion import merge,canonical
from F318_double_axis_crop_full_B_border_completion import put_exact
from F258_stock_arithmetic_exact_beam import get
from F382_orly74_mixed_pole_first_saturation_jets import join,matdyad
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def regroup(T,pi,force=False):
   T,_=merge(T)
   for step in range(10):
      old=len(T);count=Counter()
      for k in pi:
        j=(k+1)%3;l=(k+2)%3;G=defaultdict(list)
        for V in T:
           a,s=canonical(V[k]);assert a is not None
           G[a].append((s,V))
        W=[]
        for a,L in G.items():
          if len(L)==1:W.append(L[0][1]);continue
          M=fmpq_mat(len(L[0][1][j]),len(L[0][1][l]))
          for w,T0 in L:
             M+=w*fmpq_mat([[x*y for y in T0[l]]for x in T0[j]])
          R,S=rankfactor(M)
          count[k]+=len(L)-R.ncols()
          if R.ncols()==len(L) and (not force or step>0):
             W.extend(W for w,W in L);continue
          for u,v in zip(R.transpose().tolist(),S.tolist(),strict=True):
              X=[None]*3;X[k]=a;X[j]=u;X[l]=v;W.append(X)
        T=W
      T,_=merge(T)
      if len(T)==old:break
   return T
def run(path,depth):
  tt=time.perf_counter();J=json.loads((p/path).read_text());K=json.loads((p/J['source']).read_text());q,T=get(J['raw']);n=len(T);a,b,c=[len(U)for U in T[0]]
  A0,B0,C0=[[U[i]for U in T]for i in range(3)];goal=matdyad(A0,C0)*fmpq_mat(B0);S=J['C_shift_slots'];L=sum(S,[]);U=[list(range(sum(map(len,S[:i])),sum(map(len,S[:i+1]))))for i in range(3)]
  cv=lambda H:F.from_dict({(i,j):fmpq(w)for i,j,w in H});F=fmpq_mpoly_ctx.get(('x','y'))
  A=list(map(cv,K['numerators'][:n*a]));B=list(map(cv,K['numerators'][n*a:n*(a+b)]));DA=list(map(cv,J['polynomial_A_denominators']));DEN=cv(K['denominator']);DEL=cv(J['denominator'])
  W=[list(map(cv,R))for R in J['W_numerators']]
  Dlt=[[fmpq(0)]*c for _ in range(n)]
  for g,V in zip(L,J['C_shift_entries'],strict=True):
    for j,w in V:Dlt[g][j]=fmpq(w)
  H3=[[list(map(cv,R))for R in E]for E in J['E_kernels']]
  XX=fmpq_mpoly_ctx.get(('s',));vv=XX.gen(0);Z=XX.constant(0)
  TT=[];best=n+3
  for x,y in [(fmpq(0),fmpq(0)),(fmpq(1,7),fmpq(-2,9)),(fmpq(-3,7),fmpq(4,9))][:depth]:
   d0=DEN(x,y);d1=DEL(x,y);dv=[u(x,y)for u in DA]
   if not d0 or not d1 or not all(dv):continue
   Av=[[w(x,y)*dv[g]/d0 for w in A[g*a:(g+1)*a]]for g in range(n)]
   Bv=fmpq_mat([[w(x,y)/(d0*dv[g])for w in B[g*b:(g+1)*b]]for g in range(n)])
   assert matdyad(Av,C0)*Bv==goal
   Wv=fmpq_mat([[w(x,y)/d1 for w in R]for R in W])
   HR=[];widths=[len(H[0])for H in H3]
   for i,T0 in enumerate(H3):HR.extend([[fmpq(0)]*sum(widths[:i])+[w(x,y)for w in R]+[fmpq(0)]*sum(widths[i+1:])for R in T0])
   H=fmpq_mat(HR);h=H.ncols();I=ys(H.transpose())
   if len(I)!=h:continue
   K0=rows(H,I).inv();BH=K0*rows(rows(Bv,L),I);assert H*BH==rows(Bv,L)
   W0=[cols(Wv,I0)*rows(H,I0)for I0 in U]
   S0=[K0*rows(rows(V0,L),I)for V0 in W0]
   assert all(H*S1==rows(W1,L)for W1,S1 in zip(W0,S0,strict=True))
   for k in range(3):
    K1=[j for j in range(3)if j!=k]
    for r,s in ([(0,0),(fmpq(-1,2),fmpq(1,2)),(fmpq(1,2),fmpq(-1,2))]if depth>1 else [(0,0)]):
       controls=[XX.constant(0)]*3;controls[k]=vv+(-1 if k==1 else 1);controls[K1[0]]=XX.constant(r);controls[K1[1]]=XX.constant(s)
       R=[[XX.constant(int(i==j))+sum((g*F0[i,j]for g,F0 in zip(controls,S0,strict=True)),Z)for j in range(h)]for i in range(h)]
       WT=[[sum((g*F0[i,j]for g,F0 in zip(controls,W0,strict=True)),Z)for j in range(h)]for i in range(n)]
       NN,DD=bareiss(R,[[XX.constant(w)for w in V]for V in BH.tolist()],XX)
       P=mul(WT,NN,Z)
       D=fmpq_poly([DD.to_dict().get((i,),0)for i in range(max(t[0]for t in DD.to_dict())+1)])
       h0=next(i for i,v in enumerate(D.coeffs())if v)
       S11=[1/D[h0]]
       for k0 in range(1,h0+1):S11.append(-sum(D[h0+j]*S11[k0-j]for j in range(1,k0+1))/D[h0])
       def coeff(Q,e):
          if e<0:return fmpq(0)
          U=Q.to_dict();return sum(U.get((j,),0)*S11[e-j]for j in range(e+1))
       N0=[[Bv[i,j]-coeff(w,h0)for j,w in enumerate(V)]for i,V in enumerate(P)]
       N1=[[-coeff(w,h0-1)for w in V]for V in P]
       CP=[V[:]for V in C0]
       for i,L0 in enumerate(S):
          for j in L0:CP[j]=[w+controls[i](0)*z for w,z in zip(CP[j],Dlt[j],strict=True)]
       T0=[[Av[i],u,CP[i]]for i,u in enumerate(N0)if any(u)]
       TC=[[Av[i],N1[i],Dlt[i]]for i in S[k]if any(N1[i])]
       X=T0+TC
       assert matdyad([U[0]for U in X],[U[2]for U in X])*fmpq_mat([U[1]for U in X])==goal
       opt=[]
       for pi in ((0,1,2),(2,0,1),(2,1,0),(1,0,2)):
          Y=regroup(X,pi,True)
          assert matdyad([U[0]for U in Y],[U[2]for U in Y])*fmpq_mat([U[1]for U in Y])==goal
          opt.append((len(Y),pi,Y))
       r0,pi,Y=min(opt,key=lambda H:H[0]);rec=dict(x=str(x),y=str(y),pole_control=k,others=[str(r),str(s)],finite_part=[len(T0),len(TC)],rank_bound=r0,order=pi)
       if r0<best:
          name=f'2x6x8_m{r0}_Q_F395-pure-C-finite-part-{len(TT)}.txt.gz';sha=put_exact(q,Y,name);rec.update(archive=name,sha=sha);best=r0
       TT.append(rec);print(rec,time.perf_counter()-tt,flush=True)
       (p/'F395-ORLY74-COLLISION-FINITE-PART-RANK-REGROUP.json').write_text(json.dumps(dict(source=path,records=TT,seconds=time.perf_counter()-tt),separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
