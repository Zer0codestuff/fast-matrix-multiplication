"""Look for new R45 physical candidate via whole high-group channel transfers."""
import json,time,sys
from itertools import product
from flint import fmpq_mat
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
from F40_cross_group_rank_substitution import cols,rows,sha,replay
from F201_whole_pivot_pencil_transfers import solve
from F175_r45_independent_receiver_atlas import p

def run(state):
 J=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'][0];X=J['source'];Q=tuple(X['shape']);assert Q==(2,4,7)and X['ordinary_orientation']==0
 F=X['source'];S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==F);T=[tuple(C(V.tolist())for V in W)for W in outer_read(Q,S0)];assert check_q(Q,T)
 W=[next(x for x in A[0].entries()if x)for A in T];N=[A[0]/W[i]for i,A in enumerate(T)]
 P=table();G=X['group_tags'];UA=fmpq_mat([[N[x[0]].entries()[j] for x in G]for j in range(Q[0]*Q[1])])
 files=[(5,44753,'12x96x82_m44753_Q_F145-multiple-nongauge-transfers'),(6,44890,'12x96x82_m44890_Q_F163-r6-shared-half-transfer'),(5,44998,'12x96x82_m44998_Q_F136-nongauge-group-transfer'),(6,44981,'12x96x82_m44981_Q_F156-exact-any-two-level-no-transfer')]
 r,rank,fn=files[state];J=json.loads((p/(fn+'-certificate.json')).read_text());Hs=[];M0=[];a,b,c,h=(6,24,11,1)if r==5 else (6,24,10,2)
 for g,U in zip(G,J['group_instructions'],strict=True):
   M,A=C(U['new_high']),C(U['old_high']);Hs.append(M);M0.append(A)
 P0=[[P[tuple(sorted((a,b,c*len(g)+h*i)))] for i in range(Q[0]*r+1)]for g in G];replay(UA,M0,Hs);D=[];B=[]
 for i in range(6):
   Q,V=solve(Hs,UA,P0,500000);D.append(V);print('pass',i,{k:v for k,v in V.items() if k!='checked_pivots'},flush=True)
   if not Q:break
   Hs,cert=Q;B.append(cert);replay(UA,M0,Hs)
 (p/f'F202-R45-WHOLE-HIGH-GROUP-PENCIL-state{state}.json').write_text(json.dumps(dict(start=fn,base=rank,results=D,proposals=B,after=sum(P0[i][M.rank()]for i,M in enumerate(Hs)),new_high=[sha(M)for M in Hs],scope='Whole high-group matrix pivot redistribution with rank-price coupled exact recipient pencils. Scoped to one fixed C/A/B chart, not global rank.'),indent=2)+chr(10))
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 0)
