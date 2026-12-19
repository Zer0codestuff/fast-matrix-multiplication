"""Weighted rather than unit-rank exact transfers among true no-transfer-frontier gauges."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter,defaultdict
from fractions import Fraction as F
from flint import fmpq_mat,fmpq
import json,sys,time
from F107_no_transfer_p7_r25_complete_AB import table,tape,mf,mod_prof,first_nonzero
from F40_cross_group_rank_substitution import cols,rows,replay,sha,rankfactor
from F98_exceptional_receiver_cancel import search,circuits,E
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
p=Path(__file__).parent

def run(limit):
 J=json.loads((p/'F98-PUBLIC-CATALOG-DESIGNATED-RECEIVER-n12.json').read_text())['wins'][49];Q=(2,2,7);File=J['source'];S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T=[tuple(C(V.tolist())for V in U)for U in outer_read(Q,S0)];assert check_q(Q,T);W=[first_nonzero(z[0].entries())for z in T];G=J['group_tags'];r=3;P0=table();U=fmpq_mat([[(T[A[0]][0]/W[A[0]]).entries()[j]for A in G]for j in range(4)]);Rel=circuits(U,4);P=[[P0[tuple(sorted((46,47,9*len(A)+5*q)))]for q in range(6)]for A in G];
 B0,C0,W0=tape(T,G,W);qP=65521;RC=[];tm=time.perf_counter();shears=[None]+[(i,j,str(s))for i,j in product(range(7),repeat=2)if i!=j for s in (1,-1,2,-2,F(1,2),F(-1,2))]
 for g in shears:
    B=[x[:]for x in B0];V=[x[:]for x in C0]
    if g:
       i,j,k=g;s=mf(fmpq(k));
       for A in B:
          for a in range(2):A[a*7+j]=(A[a*7+j]+s*A[a*7+i])%qP
       for A in V:
          for a in range(2):A[2*i+a]=(A[2*i+a]-s*A[2*j+a])%qP
    for K in combinations(range(7),r):
       if g and ((i in K)==(j in K)):continue
       Z=mod_prof(B,V,W0,G,K);v=sum(p[k]for p,k in zip(P,Z,strict=True));
       if v<=272500:RC.append((v,g,K,Z))
 print('candidate count',len(RC),'sec',time.perf_counter()-tm,flush=True);RC.sort(key=lambda t:(t[0],t[1] is not None,0 if not t[1] else abs(F(t[1][2]))));stats=Counter();hits=[];best=258656
 Fit=([fmpq_mat(0,2*r)for g in G],[fmpq_mat(0,2*r)for g in G]);N0=len(RC)
 for i,(v,g,K,Z) in enumerate(RC[:limit]):
    H=E(7);
    if g:H[g[0],g[1]]=fmpq(g[2])
    F0=H.inv();B=[x[1]*H for x in T];C0=[F0*x[2]for x in T];M=[]
    for A in G:
       Y=fmpq_mat(2*r,2*r)
       for a0 in A:
          b=cols(B[a0],list(K)).entries();c=rows(C0[a0],list(K)).entries();Y+=fmpq_mat([[W[a0]*x*y for y in c]for x in b]);
       M.append(Y)
    Q0=M.copy();Z0=[x.rank()for x in M];v0=sum(w[x]for w,x in zip(P,Z0,strict=True));Trail=[]
    for _ in range(8):
      A,c=search(M,U,P,Fit,Rel);stats+=c
      if A is None:break
      X=C(A['raw']);M[A['pivot']]-=X
      for g0,d in A['relation']:M[g0]+=fmpq(d)*X
      Trail.append(A)
    rank=sum(w[x.rank()]for w,x in zip(P,M,strict=True));
    if rank<v0:
       replay(U,M,Q0);T0=dict(initial=v0,rank=rank,basis=sha(H),shear=g,cut=K,initial_high=Z0,after=[x.rank()for x in M],moves=Trail,final_factors=[(sha(A),sha(B))for A,B in map(rankfactor,M)]);hits.append(T0)
       if rank<best:best=rank;print('NEW',rank,'vs258656',g,K,T0['after'],flush=True)
    if i%20==0:print('at',i,'wins',len(hits),'best',best,'sec',time.perf_counter()-tm,flush=True)
 R=dict(source=File,shape=[92,94,78],prelim_num=N0,scanned=min(N0,limit),hits=len(hits),best=best,matched_no_transfer=258656,stats=stats,samples=hits,seconds=time.perf_counter()-tm,scope='weighted exact exception rank-one transfers arity≤4, no increase on more than one receiver, finite one-shear C atlas, same AB allocations. Comparator complete measured F107 menu, no global priority.');(p/f'F115-KAUERS-R25-WEIGHTED-TRANSFER-n{limit}.json').write_text(json.dumps(R,indent=2)+'\n');print({k:v if k!='samples'else len(v)for k,v in R.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
