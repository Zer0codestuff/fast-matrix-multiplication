"""Simultaneous designated receiving rank drops in a shared-half transfer, exact linear solve."""
from pathlib import Path
import json,time,sys
from itertools import product,combinations
from flint import fmpq_mat,fmpq
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,sha,replay,try_column,ys
from F141_post_nongauge_transfer_search import incidence_dirs
from F149_shared_half_independent_receivers import kron,priced
from F98_exceptional_receiver_cancel import E
p=Path(__file__).parent

def search(M,U,Pr,kdrop=2):
 t=time.perf_counter();old=priced(M,Pr);B=None;win=old;count=0;feasible=0;K0=0;N0=len(M)
 for side in range(2):
   H=M if not side else [A.transpose()for A in M];P=[rankfactor(h)for h in H];dims=[L.ncols()for L,R in P];AN=[null(L.transpose()).transpose()for L,R in P];nr=H[0].ncols();Ar=[[U[i,g]for i in range(U.nrows())]for g in range(N0)];n0=U.nrows()*nr
   full=[[kron(A,b)for b in E(nr).tolist()]for A in Ar];span=[[kron(A,b)for b in R.tolist()]for A,(L,R) in zip(Ar,P,strict=True)];Inv=[]
   for L,R in P:
      j=ys(L.transpose());Inv.append((j,rows(L,j).inv()if j else None))
   for pi,(L,R) in enumerate(P):
      r=dims[pi]
      if not r:continue
      D=incidence_dirs([A*L for A in AN],r)
      for x,fit in D:
        Y=L*x;choice=[g for g in range(N0)if g!=pi and fit>>g&1 and dims[g]];coord={}
        for g in choice:
          j,I=Inv[g];k=I*rows(Y,j);assert P[g][0]*k==Y;coord[g]=k
        for kdrop0 in range(1,min(kdrop,len(choice))+1):
         for sinks in combinations(choice,kdrop0):
          margin=Pr[pi][r]-Pr[pi][r-1]+sum(Pr[g][dims[g]]-Pr[g][dims[g]-1]for g in sinks)
          if margin<=old-win:continue
          goal=fmpq_mat([[0]for _ in range(n0)]+[[1]]+[[-1]for _ in sinks]);dt=[0]*kdrop0
          rho=[kron([-a for a in Ar[pi]],v)+[x[k,0],*dt]for k,v in enumerate(R.tolist())];li=[(pi,i,-1)for i in range(r)]
          extra0=[g for g in range(N0) if g!=pi and g not in sinks and not fit>>g&1 and dims[g]+1<len(Pr[g])and (Pr[g][dims[g]+1]-Pr[g][dims[g]]<margin-old+win)]
          for extra in [None]+extra0:
           Z=rho[:];tag=li[:]
           for g in range(N0):
              if g==pi:continue
              use=(bool(fit>>g&1)or g==extra)and g not in sinks;J=full[g] if use else span[g]
              for j,b in enumerate(J):
                 q=[0]*(kdrop0+1)
                 if g in sinks:q[sinks.index(g)+1]=coord[g][j,0]
                 Z.append(b+q);tag.append((g,j,int(use)))
           K=fmpq_mat(list(zip(*Z,strict=True)));z=try_column(K,goal);count+=1
           if z is None:continue
           feasible+=1;res={};actual={};corr={}
           for i,w in z:
              g,j,typ=tag[i];T=rows(R,[j]) if g==pi else rows(E(nr),[j]) if typ else rows(P[g][1],[j]);corr[g]=corr.get(g,fmpq_mat(1,nr))+w*T
           assert pi in corr
           for g,D0 in corr.items():
              K0=Y*D0;res[g]=H[g]-K0 if g==pi else H[g]+K0;actual[g]=res[g]if not side else res[g].transpose()
           assert res[pi].rank()==r-1 and all(res[g].rank()==dims[g]-1 for g in sinks)
           D0=M.copy()
           for g,A in actual.items():D0[g]=A
           cost=priced(D0,Pr)
           if cost>=win:continue
           replay(U,M,D0);win=cost;B=(D0,dict(old=old,after=cost,side=side,pivot=pi,designated=sinks,left=sha(Y),independent_rows={str(g):sha(v)for g,v in corr.items()},rank_changes=[(g,dims[g],D0[g].rank())for g in corr],matrix_changes={str(g):sha(D0[g]-M[g])for g in corr}));print('improved',old,cost,pi,sinks,side,B[1]['rank_changes'],time.perf_counter()-t,flush=True)
 return B,dict(cases=count,feasible=feasible,seconds=time.perf_counter()-t)

def run(r0):
 J=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'][0];X=J['source'];Q=tuple(X['shape']);assert Q==(2,4,7)and X['ordinary_orientation']==0;File=X['source'];S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T0=outer_read(Q,S0);T=[tuple(C(V.tolist())for V in U)for U in T0];assert check_q(Q,T);W=[next(x for x in z[0].entries()if x)for z in T];N=[Z[0]/W[i]for i,Z in enumerate(T)]
 P=table();D=[];t0=time.perf_counter();G=X['group_tags'];sz=tuple(map(len,G));n=len(G);UA=fmpq_mat([[N[x[0]].entries()[j] for x in G]for j in range(Q[0]*Q[1])])
 if r0==5:
   V=json.loads((p/'12x96x82_m44753_Q_F145-multiple-nongauge-transfers-certificate.json').read_text());Hs=[];M0=[];a,b,c,h=J['params'];cut=X['cut']
   for g,U in zip(G,V['group_instructions'],strict=True):
      M,A=C(U['new_high']),C(U['old_high']);Hs.append(M);M0.append(A)
 else:
   V=json.loads((p/'F161-R6-OPTIMUM-POST-TRANSFER-SEARCH-k4.json').read_text())['result'];Hs=list(map(C,V['new_matrices']));M0=list(map(C,V['old_matrices']));a,b,c,h=V['params'];cut=V['cut']
 r=len(cut);P0=[[P[tuple(sorted((a,b,c*m+h*i)))] for i in range(Q[0]*r+1)]for m in sz];base=priced(Hs,P0);replay(UA,M0,Hs)
 moves=[];stats=[]
 for i in range(10):
   B,V=search(Hs,UA,P0);stats.append(V)
   if B is None:break
   Hs=B[0];moves.append(B[1]);replay(UA,M0,Hs)
 O=dict(source=File,shape=J['actual_shape'],base=base,rank=priced(Hs,P0),moves=moves,stats=stats,ranks=[M.rank()for M in Hs],matrices=[sha(M)for M in Hs],seconds=time.perf_counter()-t0,scope='Common left (or transposed common right) pivot vector with independent receiving rows and up to two designated receiving rank drops enforced with separate exact linear conditions. Other receivers preserve one-sided span or at most one priced arbitrary receiver. Sampled incidence directions, not complete continuous directional or objective optimization.')
 (p/f'F165-INDEPENDENT-HALF-DESIGNATED-MULTIDROP-R45-r{r0}.json').write_text(json.dumps(O,indent=2)+chr(10));print({k:v if k not in ('moves','matrices')else len(v)for k,v in O.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
