"""Small exact four-A / three-C compatibility and new boundary menus."""
from itertools import product
from random import Random
from flint import fmpq,fmpq_mat
from F40_cross_group_rank_substitution import cols,rows,ys
from F384_orly74_pure_C_shift_transport_scout import purec
from F258_stock_arithmetic_exact_beam import get
from F382_orly74_mixed_pole_first_saturation_jets import join,matdyad
from F205_multivariate_B_pencil_Krylov import closure
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def run():
  tt=time.perf_counter();J=json.loads((p/'F342-ORLY74-C-FIXED-JOINT-PENCILS-cap100.json').read_text())
  K=json.loads((p/'F341-ORLY74-C-FIXED-EXACT-RATIONAL-PENCILS-menu1.json').read_text())
  q,T=get('2x6x8_m74_Q_F135-Orly.txt.gz');n=len(T);A,B,C=[[U[j]for U in T]for j in range(3)];a,b,c=[len(U[0])for U in (A,B,C)]
  C0=purec('F365-ORLY74-FIXED-C-NONLINEAR-RATIONAL-ARCS-k30-p2305843009213693951.json',C);S=[[g for g,V in enumerate(U)if any(V)]for U in C0];L=sum(S,[])
  P0=matdyad(A,C);I=ys(P0.transpose());Q0=rows(P0,I).inv();D=sorted(set(range(a*c))-set(I));Y=P0*fmpq_mat(B)
  R=[];rng=Random(398)
  for tag in J['joint_charts'][:12]:
    Y0=[[[fmpq(w)for w in U]for U in K['records'][i]['linear_A']]for i in tag]
    RR0=[]
    for z in [(fmpq(i+1,i+5)for i in range(len(tag)))]+[tuple(fmpq(rng.randrange(-3,4),rng.randrange(2,7))for i in tag)for _ in range(4)]:
       z=tuple(z)
       A1=[[A[g][i]+sum(w*U[g][i]for w,U in zip(z,Y0,strict=True))for i in range(a)]for g in range(n)]
       P=matdyad(A1,C);PI=rows(P,I)
       if not PI.det():continue
       PI=PI.inv();PJ=rows(P,D)
       B1=PI*rows(Y,I);assert P*B1==Y
       H=[];E=[]
       for Z,V in zip(C0,S,strict=True):
         M=matdyad([A1[g]for g in V],[Z[g]for g in V]);Q=PI*rows(M,I)
         H.append(rows(Q,L));E.append(rows(M,D)-PJ*Q)
       G=[];F=[]
       for i,V in enumerate(S):
          W=fmpq_mat(len(L),len(L));Z=fmpq_mat(len(D),len(L));w0=sum(map(len,S[:i]))
          for j,k in product(range(len(L)),range(len(V))):W[j,k+w0]=H[i][j,k]
          for j,k in product(range(len(D)),range(len(V))):Z[j,k+w0]=E[i][j,k]
          G.append(W);F.append(Z)
       X=closure(rows(B1,L),G,F);rec=[list(map(str,z)),None if X is None else X.ncols()]
       RR0.append(rec)
    R.append(dict(A_linear_tags=tag,exact_Krylov_ranks=RR0));print(R[-1],time.perf_counter()-tt,flush=True)
  (p/'F398-ORLY74-FOUR-A-THREE-C-SCOUT.json').write_text(json.dumps(dict(records=R,seconds=time.perf_counter()-tt),separators=(',',':'))+'\n')
if __name__=='__main__':run()
