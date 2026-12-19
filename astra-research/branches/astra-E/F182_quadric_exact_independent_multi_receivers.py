"""Exact continuous L/R common-half solve for two designated receiver rank drops."""
from pathlib import Path
import json,time,sys
from itertools import product,combinations
from collections import Counter
from flint import fmpq_mat,fmpq
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,sha,replay,try_column,ys
from F120_exact_singleton_kill_cover import R,mat
from F149_shared_half_independent_receivers import kron,priced
from F98_exceptional_receiver_cancel import E,solve
from F182_three_normalizations_exact_quadric import solve_three
p=Path(__file__).parent
def ambients(W,k):
   W0=[R(mat((),k),z)for z in W];V=[mat(z,k)for z in sorted(set(W0))if 0<len(z)<k];U=[()];seen={()}
   for z in U:
      A=mat(z,k)
      for v in V:
         u=R(A,v)
         if len(u)<k and u not in seen:seen.add(u);U.append(u)
   A=[]
   for z in U:
      Z=null(mat(z,k));fit=sum(1<<i for i,B in enumerate(W)if not any((B*Z).entries()))
      A.append((Z,fit))
   return A

def search(M,U,Pr,extra_cap=1):
 t=time.perf_counter();old=priced(M,Pr);B=None;win=old;N0=len(M);ct=Counter()
 for side in range(2):
   H=M if not side else [A.transpose()for A in M];P=[rankfactor(h)for h in H];dims=[L.ncols()for L,R0 in P];AN=[null(L.transpose()).transpose()for L,R0 in P];nr=H[0].ncols();Ar=[[U[i,g]for i in range(U.nrows())]for g in range(N0)];n0=U.nrows()*nr
   V=E(nr);full=[[kron(A,b)for b in V.tolist()]for A in Ar];span=[[kron(A,b)for b in R0.tolist()]for A,(L,R0) in zip(Ar,P,strict=True)];Inv=[]
   for L,R0 in P:
      j=ys(L.transpose());Inv.append((j,rows(L,j).inv()if j else None))
   C0={}
   for pi,(L,R0) in enumerate(P):
      r=dims[pi]
      if not r:continue
      # Incidence carrier X ranges over every possible common-column fit mask.
      for X,fit in ambients([A*L for A in AN],r):
       if fit.bit_count()<2:continue
       eligible=[g for g in range(N0)if g!=pi and fit>>g&1 and dims[g]]
       for sinks in combinations(eligible,2):
          gain=Pr[pi][r]-Pr[pi][r-1]+sum(Pr[g][dims[g]]-Pr[g][dims[g]-1]for g in sinks)
          if gain<=old-win:continue
          XS={}
          for sink in sinks:
             j,I=Inv[sink];XS[sink]=I*rows(L*X,j);assert P[sink][0]*XS[sink]==L*X
          extra0=[g for g in range(N0)if g!=pi and g not in sinks and not fit>>g&1 and dims[g]+1<len(Pr[g])and Pr[g][dims[g]+1]-Pr[g][dims[g]]<gain-old+win]
          extra_cost={g:Pr[g][dims[g]+1]-Pr[g][dims[g]]for g in extra0}
          for extras in (q for c in range(extra_cap+1) for q in combinations(extra0,c)):
             if sum(extra_cost[g]for g in extras)>=gain-old+win:continue
             use=(fit|sum(1<<g for g in extras))&~((1<<pi)|sum(1<<g for g in sinks));key=(pi,sinks,use);ct['ambient branches']+=1
             if key not in C0:
               J=[];tags=[];start=[]
               for g in range(N0):
                  start.append(len(J));scalar=int(bool(use>>g&1));O=full[g] if scalar else span[g]
                  if g==pi:O=[[-v for v in b]for b in O]
                  J.extend(O);tags.extend((g,j,scalar)for j in range(len(O)))
               if not J:continue
               Z=fmpq_mat(list(zip(*J,strict=True)));K=null(Z);C0[key]=(K,start,tags);ct['linear kernels']+=1
             K,start,tags=C0[key]
             if not K.ncols():continue
             Kp=rows(K,list(range(start[pi],start[pi]+r)));F0=[Kp.transpose()*X]
             for sink in sinks:
                Ks=rows(K,list(range(start[sink],start[sink]+dims[sink])));F0.append(Ks.transpose()*XS[sink])
             q=solve_three(F0,[1]+[-1]*len(sinks));ct['paired exact continuous solves']+=1;ct['latent dimension ' + str(F0[0].ncols())]+=1
             if q is None:continue
             ct['feasible paired branch']+=1;x,y=q;Y=L*(X*x);z=K*y;D={};corr={}
             for i,w in enumerate(z.entries()):
                if not w:continue
                g,j,typ=tags[i];T=rows(V,[j])if typ else rows(P[g][1],[j]);corr[g]=corr.get(g,fmpq_mat(1,nr))+w*T
             assert pi in corr and all(g in corr for g in sinks)
             for g,v0 in corr.items():
                A=H[g]-Y*v0 if g==pi else H[g]+Y*v0;D[g]=A if not side else A.transpose()
             Q=M[:]
             for g,A in D.items():Q[g]=A
             assert Q[pi].rank()==r-1 and all(Q[g].rank()==dims[g]-1 for g in sinks)
             cost=priced(Q,Pr)
             if cost>=win:continue
             replay(U,M,Q);win=cost;B=(Q,dict(old=old,after=cost,side=side,pivot=pi,designated=sinks,priced_optional=extras,left=sha(Y),independent_rows={str(g):sha(v)for g,v in corr.items()},rank_changes=[(g,dims[g],Q[g].rank())for g in corr],matrix_changes={str(g):sha(Q[g]-M[g])for g in corr}))
             print('improved',old,cost,pi,sinks,side,B[1]['rank_changes'],time.perf_counter()-t,flush=True)
 return B,dict(counts=ct,seconds=time.perf_counter()-t)

def run(cap=1):
 J=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'][0];X=J['source'];Q=tuple(X['shape']);assert Q==(2,4,7)and X['ordinary_orientation']==0;File=X['source'];S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T0=outer_read(Q,S0);T=[tuple(C(V.tolist())for V in U)for U in T0];assert check_q(Q,T);W=[next(x for x in z[0].entries()if x)for z in T];N=[Z[0]/W[i]for i,Z in enumerate(T)]
 P=table();D=[];t0=time.perf_counter();G=X['group_tags'];sz=tuple(map(len,G));n=len(G);UA=fmpq_mat([[N[x[0]].entries()[j] for x in G]for j in range(Q[0]*Q[1])])
 files=[(5,44753,'12x96x82_m44753_Q_F145-multiple-nongauge-transfers'),(6,44890,'12x96x82_m44890_Q_F163-r6-shared-half-transfer'),(5,44998,'12x96x82_m44998_Q_F136-nongauge-group-transfer'),(6,44981,'12x96x82_m44981_Q_F156-exact-any-two-level-no-transfer')]
 for r0,rank,fn in files:
   V=json.loads((p/(fn+'-certificate.json')).read_text());Hs=[];M0=[];a,b,c,h=(6,24,11,1)if r0==5 else (6,24,10,2)
   for g,U in zip(G,V['group_instructions'],strict=True):
      M,A=C(U['new_high']),C(U['old_high']);Hs.append(M);M0.append(A)
   P0=[[P[tuple(sorted((a,b,c*m+h*i)))] for i in range(Q[0]*r0+1)]for m in sz];base=priced(Hs,P0);assert base==rank;replay(UA,M0,Hs)
   moves=[];stats=[]
   for i in range(10):
      B,V=search(Hs,UA,P0,cap);stats.append(V)
      if B is None:break
      Hs=B[0];moves.append(B[1]);replay(UA,M0,Hs)
   O=dict(source=File,start=fn,shape=J['actual_shape'],base=base,rank=priced(Hs,P0),moves=moves,stats=stats,ranks=[M.rank()for M in Hs],matrices=[sha(M)for M in Hs]);D.append(O);print({k:v if k not in ('moves','matrices')else len(v)for k,v in O.items()},flush=True)
   (p/('F182-QUADRIC-COMPLETE-INDEPENDENT-RECEIVER-R45.json' if cap==1 else f'F183-QUADRIC-INDEPENDENT-OPTIONAL-{cap}-RECEIVER-R45.json')).write_text(json.dumps(dict(records=D,seconds=time.perf_counter()-t0,max_optional_priced_receivers=cap,scope='Complete rational common-half direction on incidence carriers of any dimension for two designated sinks and arbitrary receiver nullity. Two receiver-zero normalization equations after eliminating conservation yield rank-one determinantal loci from two linear rows; rational lines/conics and finite residuals solved exactly. Fixed span contract and at most the recorded number of optional priced recipients.'),indent=2)+chr(10))
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 1)
