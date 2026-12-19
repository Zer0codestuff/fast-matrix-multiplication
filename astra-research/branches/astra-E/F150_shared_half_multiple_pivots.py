"""Simultaneous rank-one pivot drops and independent receivers sharing one physical half."""
from pathlib import Path
from itertools import product,combinations
import json,time,sys
from flint import fmpq_mat
from F33_p7_pencil_atlas import C
from F107_no_transfer_p7_r25_complete_AB import table
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,sha,replay,try_column,ys
from F141_post_nongauge_transfer_search import incidence_dirs
from F98_exceptional_receiver_cancel import E
from F149_shared_half_independent_receivers import kron,priced
p=Path(__file__).parent

def search(M,U,Pr,depth0,max_extra=1):
 t=time.perf_counter();old=priced(M,Pr);B=None;win=old;count=0;feasible=0;N0=len(M)
 for side in range(2):
   H=M if not side else [A.transpose() for A in M];P=[rankfactor(h)for h in H];dims=[L.ncols()for L,R in P];AN=[null(L.transpose()).transpose()for L,R in P];nr=H[0].ncols();Ar=[[U[i,g]for i in range(U.nrows())]for g in range(N0)];n0=U.nrows()*nr
   full=[[kron(A,b)for b in E(nr).tolist()]for A in Ar];span=[[kron(A,b)for b in R.tolist()]for A,(L,R) in zip(Ar,P,strict=True)];ray={}
   Inv=[]
   for L,R in P:
      j=ys(L.transpose());Inv.append((j,rows(L,j).inv()if j else None))
   for pi,(L,R) in enumerate(P):
      r=dims[pi]
      if not r:continue
      D=incidence_dirs([A*L for A in AN],r)
      for x,fit in D:
         if fit.bit_count()<2:continue
         Y=L*x;w=next(x for x in Y.entries()if x);Y=Y/w;ray[sha(Y)]=(Y,fit)
   print('side,common_candidate_rays',side,len(ray),flush=True)
   for Y,fit in ray.values():
     px=[g for g in range(N0)if fit>>g&1 and dims[g]>0]
     for npi in range(2,min(len(px),depth0)+1):
      for pivot in combinations(px,npi):
         if not any(dims[g]==1 for g in pivot):continue
         margin=sum(Pr[g][dims[g]]-Pr[g][dims[g]-1]for g in pivot)
         if margin<old-win:continue
         target=fmpq_mat([[0]for _ in range(n0)]+[[1]for _ in pivot]);rho=[];li=[]
         for j,g in enumerate(pivot):
            jj,II=Inv[g];k=II*rows(Y,jj);L,R=P[g];assert L*k==Y
            for i,z in enumerate(R.tolist()):
              t0=[0]*npi;t0[j]=k[i,0];rho.append(kron([-a for a in Ar[g]],z)+t0);li.append((g,i,-1))
         extra=[g for g in range(N0)if g not in pivot and not fit>>g&1 and dims[g]+1<len(Pr[g])and Pr[g][dims[g]+1]-Pr[g][dims[g]]<=margin-old+win]
         for Ex in [()]+[b for k in range(1,max_extra+1)for b in combinations(extra,k)if sum(Pr[g][dims[g]+1]-Pr[g][dims[g]]for g in b)<=margin-old+win]:
           Z=rho[:];tag=li[:]
           for g in range(N0):
              if g in pivot:continue
              use=bool(fit>>g&1)or g in Ex;J=full[g] if use else span[g]
              Z.extend([t+[0]*npi for t in J]);tag.extend((g,j,int(use))for j in range(len(J)))
           K=fmpq_mat(list(zip(*Z,strict=True)));z=try_column(K,target);count+=1
           if z is None:continue
           feasible+=1;res={};actual={};corr={}
           for i,w in z:
              g,j,typ=tag[i]
              T=rows(P[g][1],[j]) if g in pivot else rows(E(nr),[j]) if typ else rows(P[g][1],[j])
              corr[g]=corr.get(g,fmpq_mat(1,nr))+w*T
           assert all(pi in corr for pi in pivot)
           for g,D0 in corr.items():
              K0=Y*D0;res[g]=H[g]-K0 if g in pivot else H[g]+K0;actual[g]=res[g]if not side else res[g].transpose()
           assert all(res[pi].rank()==dims[pi]-1 for pi in pivot)
           D0=M.copy()
           for g,A in actual.items():D0[g]=A
           cost=priced(D0,Pr)
           if cost>=win:continue
           replay(U,M,D0);win=cost;B=(D0,dict(old=old,after=cost,side=side,pivots=pivot,left=sha(Y),independent_rows={str(g):sha(v)for g,v in corr.items()},rank_changes=[(g,dims[g],D0[g].rank())for g in corr],matrix_changes={str(g):sha(D0[g]-M[g])for g in corr}));print('improved',old,cost,pivot,side,B[1]['rank_changes'],time.perf_counter()-t,flush=True)
 return B,dict(cases=count,feasible=feasible,seconds=time.perf_counter()-t)

def run(k,extra):
 J=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'][0];X=J['source'];Q=tuple(X['shape']);assert Q==(2,4,7)and X['ordinary_orientation']==0;File=X['source'];P=table();D=[];t0=time.perf_counter();G=X['group_tags'];sz=tuple(map(len,G));n=len(G);a,b,c,h=J['params'];cut=X['cut'];r=len(cut);H0=X['move'];P0=[[P[tuple(sorted((a,b,c*m+h*i)))] for i in range(Q[0]*r+1)]for m in sz]
 F=json.loads((p/'12x96x82_m44753_Q_F145-multiple-nongauge-transfers-certificate.json').read_text());Hs=[];M0=[];AF=[];dim=Q[1]*r,Q[0]*r
 for g,U in zip(G,F['group_instructions'],strict=True):
   M,A=C(U['new_high']),C(U['old_high']);Hs.append(M);M0.append(A)
 # Independent normalized outer coefficients, rather than private compiler support.
 from E48_outer_flag_gauges import read as outer_read
 from five_cut_transport import ROOT
 from F68_block_channel_transfer_scout import check_q
 S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T0=outer_read(Q,S0);T=[tuple(C(V.tolist())for V in U)for U in T0];assert check_q(Q,T)
 N=[A[0]/next(x for x in A[0].entries()if x)for A in T];UA=fmpq_mat([[N[x[0]].entries()[j] for x in G]for j in range(Q[0]*Q[1])])
 assert priced(Hs,P0)==44753;replay(UA,M0,Hs)
 moves=[];stats=[]
 for i in range(10):
   B,V=search(Hs,UA,P0,k,extra);stats.append(V)
   if B is None:break
   Hs=B[0];moves.append(B[1]);replay(UA,M0,Hs)
 O=dict(source=File,shape=J['actual_shape'],base=44753,rank=priced(Hs,P0),moves=moves,stats=stats,ranks=[M.rank()for M in Hs],matrices=[sha(M)for M in Hs],seconds=time.perf_counter()-t0,pivot_cap=k,priced_receivers_cap=extra,scope='Multiple simultaneously dropped pivot ranks share one physical half. Independent remaining halves obtained by a single exact linear system with separate normalizations for each pivot; receiver span restrictions prove one-sided containment or price permitted increases. Incidence-span basis sample and exact one linear witness per branch, not complete continuous directional or objective optimization.')
 (p/f'F150-SHARED-HALF-MULTIPLE-PIVOTS-k{k}-x{extra}.json').write_text(json.dumps(O,indent=2)+chr(10));print({k:v if k not in ('moves','matrices')else len(v)for k,v in O.items()},flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
