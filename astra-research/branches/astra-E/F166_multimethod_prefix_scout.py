"""Look for better exact terminal charts from rank-transfer prefixes, not just from the incumbent."""
from pathlib import Path
import json,time,sys
from itertools import product
from flint import fmpq_mat
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
from F40_cross_group_rank_substitution import cols,rows,sha,replay
from F149_shared_half_independent_receivers import search as independent,priced
from F150_shared_half_multiple_pivots import search as multi
from F165_independent_half_designated_multidrop import search as multidrop
p=Path(__file__).parent
def run():
 J=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'][0];X=J['source'];Q=tuple(X['shape']);assert Q==(2,4,7)and X['ordinary_orientation']==0;File=X['source'];S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T0=outer_read(Q,S0);T=[tuple(C(V.tolist())for V in U)for U in T0];assert check_q(Q,T);W=[next(x for x in z[0].entries()if x)for z in T];N=[Z[0]/W[i]for i,Z in enumerate(T)]
 P=table();D=[];t0=time.perf_counter();G=X['group_tags'];sz=tuple(map(len,G));n=len(G);UA=fmpq_mat([[N[x[0]].entries()[j] for x in G]for j in range(Q[0]*Q[1])])
 files=[(5,44998,'12x96x82_m44998_Q_F136-nongauge-group-transfer'),(5,44911,'12x96x82_m44911_Q_F142-three-nongauge-transfers'),(6,44981,'12x96x82_m44981_Q_F156-exact-any-two-level-no-transfer'),(6,44890,'12x96x82_m44890_Q_F163-r6-shared-half-transfer')];B0=44753;out=[]
 for r0,rank,fn in files:
   V=json.loads((p/(fn+'-certificate.json')).read_text());Hs=[];M0=[];a,b,c,h=(6,24,11,1)if r0==5 else (6,24,10,2)
   for g,U in zip(G,V['group_instructions'],strict=True):
      M,A=C(U['new_high']),C(U['old_high']);Hs.append(M);M0.append(A)
   P0=[[P[tuple(sorted((a,b,c*m+h*i)))] for i in range(Q[0]*r0+1)]for m in sz];base=priced(Hs,P0);assert base==rank;replay(UA,M0,Hs)
   moves=[];stats=[]
   for i in range(10):
      X,F=independent(Hs,UA,P0);Y,G0=multi(Hs,UA,P0,3,1);Z,G1=multidrop(Hs,UA,P0)
      A80=[(rank0[1]['after'],rank0)for rank0 in (X,Y,Z)if rank0]
      stats.append(dict(single=F,multi=G0,multidrop=G1))
      if not A80:break
      cost,B=min(A80,key=lambda w:w[0]);Hs=B[0];moves.append(B[1]);replay(UA,M0,Hs)
      print('prefix',fn,'pass',i,'rank',cost,'pivot',B[1].get('pivots',B[1].get('pivot')),flush=True)
   c0=priced(Hs,P0);O=dict(source=File,start=fn,shape=J['actual_shape'],base=base,rank=c0,moves=moves,stats=stats,ranks=[M.rank()for M in Hs],matrices=[sha(M)for M in Hs]);out.append(O);print({k:v if k not in ('moves','matrices')else len(v)for k,v in O.items()},flush=True)
 (p/'F166-R45-MULTIMETHOD-PREFIX-SCOUT.json').write_text(json.dumps(dict(results=out,seconds=time.perf_counter()-t0,scope='Finite sampled-direction exact linear common-half transfer methods from verified rational prefixes. Not an optimum or general lower.'),indent=2)+chr(10))
if __name__=='__main__':run()
