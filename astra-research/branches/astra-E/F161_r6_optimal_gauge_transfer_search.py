"""Cross-group shifts starting from the exact best r=6 no-transfer profile."""
from pathlib import Path
import json,time,sys
from flint import fmpq_mat,fmpq
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
from F98_exceptional_receiver_cancel import search as exceptional,circuits
from F40_cross_group_rank_substitution import cols,rows,sha,replay
from F141_post_nongauge_transfer_search import price_search
from F149_shared_half_independent_receivers import search as independent
from F150_shared_half_multiple_pivots import search as multi
p=Path(__file__).parent
def run():
  F=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'];X=F[0]['source'];Q=tuple(X['shape']);assert Q==(2,4,7)and X['ordinary_orientation']==0;File=X['source'];S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T0=outer_read(Q,S0);T=[tuple(C(V.tolist())for V in U)for U in T0];assert check_q(Q,T);W=[next(x for x in z[0].entries()if x)for z in T];N=[Z[0]/W[i]for i,Z in enumerate(T)]
  P=table();D=[];t0=time.perf_counter();G=X['group_tags'];sz=tuple(map(len,G));n=len(G);UA=fmpq_mat([[N[x[0]].entries()[j] for x in G]for j in range(Q[0]*Q[1])]);Rel=circuits(UA,int(sys.argv[1]));print('circuits',len(Rel),flush=True)
  W1=json.loads((p/'12x96x82_m44981_Q_F156-exact-any-two-level-no-transfer-certificate.json').read_text());GG=C(W1['outer_gauge']);GI=GG.inv();T=[(A,B*GG,GI*D0)for A,B,D0 in T];assert check_q(Q,T)
  a,b,c,h=6,24,10,2;cut=list(range(6));r=len(cut);P0=[[P[tuple(sorted((a,b,c*m+h*i)))] for i in range(Q[0]*r+1)]for m in sz]
  M=[];dim=(Q[1]*r,Q[0]*r)
  for g in G:
    U=fmpq_mat(*dim)
    for t in g:
       f=cols(T[t][1],cut).entries();z=rows(T[t][2],cut).entries();U+=fmpq_mat([[W[t]*x*y for y in z]for x in f]);
    M.append(U)
  M0=M[:];assert [U.rank()for U in M]==W1['profiles'];assert sum(P0[i][M[i].rank()]for i in range(n))==44981
  Fits=tuple([fmpq_mat(0,d)for _ in range(n)]for d in dim);stats=[];rec=[]
  for i in range(10):
    old=sum(P0[j][U.rank()]for j,U in enumerate(M))
    R,K=price_search(M,UA,P0,Fits,True)
    H,Ct=exceptional(M,UA,P0,Fits,Rel);stats.append(dict(simple=K,exceptional=Ct))
    if R is None and H is None:
       K,V0=independent(M,UA,P0);stats[-1]['independent']=V0
       if K:
          M,A0=K;rec.append(dict(kind='independent common half',**A0));replay(UA,M0,M);continue
       K,V0=multi(M,UA,P0,3,1);stats[-1]['independent_multi']=V0
       if K:
          M,A0=K;rec.append(dict(kind='independent multi-pivot common half',**A0));replay(UA,M0,M);continue
       break
    if H and (R is None or old-H['rank']>R[0]['saving']):
       A=C(H['raw']);M[H['pivot']]-=A
       for j,w in H['relation']:M[j]+=fmpq(w)*A
       rec.append(dict(kind='exceptional',**H))
    else:
       R,U=R
       for j,A in U:M[j]=A
       rec.append(dict(kind='one priced recipient',**R))
    replay(UA,M0,M)
    print('pass',i,old,'->',sum(P0[j][U.rank()]for j,U in enumerate(M)),rec[-1]['kind'],flush=True)
  best=sum(P0[j][A.rank()]for j,A in enumerate(M));item=dict(shape=W1['shape'],before=44981,after=best,ranks=[A.rank()for A in M],moves=rec,counts=stats,cut=cut,params=[a,b,c,h],old_matrices=[sha(M)for M in M0],new_matrices=[sha(A)for A in M],C_gauge=W1['outer_gauge'])
  (p/f'F161-R6-OPTIMUM-POST-TRANSFER-SEARCH-k{sys.argv[1]}.json').write_text(json.dumps(dict(source=File,seconds=time.perf_counter()-t0,circuits=len(Rel),result=item,scope='Initialize exact F156 rational gauge at the optimum of no-transfer across any two C widths. Exact weighted rank-one, exceptional recipient and independent common-half/multiple-pivot transfers; same group palette and fixed other widths. Finite short-circuit search only.'),indent=2)+chr(10));print({k:v if k not in ('old_matrices','new_matrices')else len(v)for k,v in item.items()},flush=True)
if __name__=='__main__':run()
