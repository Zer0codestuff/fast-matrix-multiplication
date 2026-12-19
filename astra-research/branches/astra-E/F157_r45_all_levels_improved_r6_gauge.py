"""Exact arbitrary-width C partitions for selected r45 no-transfer C gauges."""
from pathlib import Path
from itertools import product, permutations, combinations
from collections import Counter
import json,time,subprocess
from flint import fmpq_mat
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
from F120_exact_singleton_kill_cover import matrix
from F40_cross_group_rank_substitution import cols,rows,sha
from F98_exceptional_receiver_cancel import E
p=Path(__file__).parent
def run():
 J=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'][0];X=J['source'];Q=tuple(X['shape']);assert Q==(2,4,7)and X['ordinary_orientation']==0;File=X['source'];S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T0=outer_read(Q,S0);T=[tuple(C(V.tolist())for V in U)for U in T0];assert check_q(Q,T);W=[next(x for x in z[0].entries()if x)for z in T];G=X['group_tags'];d=Q[2];t=time.time()
 P=table();Pr=[0]+[P[tuple(sorted((6,24,z)))]for z in range(1,97)]+[10**8]*150;assert all(a<=b for a,b in zip(Pr,Pr[1:]))
 Z0=json.loads((p/'F123-R45-EXACT-SINGLETON-ATLAS-orientation0.json').read_text())['cases'][0];assert Z0['r']==5;nonT=json.loads((p/'12x96x82_m45069_Q_F139-exact-no-transfer-certificate.json').read_text())
 Best=[sha(E(d)),tuple(tuple(w)for w in nonT['outer_gauge'])]
 def cost(R):return sum(Pr[11*len(g)+v]for g,v in zip(G,R,strict=True))
 for u in sorted(Z0['certified_rank_vectors'],key=lambda t:cost(t['ranks']))[:12]:
    q=tuple(tuple(w)for w in u['G'])
    if q not in Best:Best.append(q)
 W0=json.loads((p/'F155-R45-R6-SHARED-MISSING-RAY-CERTIFICATE.json').read_text())['best'];W1=tuple(tuple(w)for w in W0['G'])
 if W1 not in Best:Best.append(W1)
 V={};records=[]
 for i,h in enumerate(Best):
    A=C(h);B=A.inv();R={k:tuple(t.rank()for t in matrix(T,cols(A,s),rows(B,s),G,W)) for j in range(1,d+1)for s in combinations(range(d),j)for k in [sum(1<<l for l in s)]};R[0]=(0,)*len(G);assert all(t==len(u)for t,u in zip(R[127],G,strict=True))
    for perm in permutations(range(d)):
       S=[sum(1<<w for w in perm[:i])for i in range(1,d+1)];U=[R[q]for q in S];L=[]
       for g,C0 in enumerate(G):
          Q0=[]
          for i0 in range(len(C0)):
             a=next(j for j,v in enumerate(U)if v[g]>i0);Q0.append(a)
          L.append(tuple(Q0))
       z=tuple(sorted(Counter(L).items()));V.setdefault(z,(i,perm,L))
    print('gauge',i,'profiles',len(V),'seconds',time.time()-t,flush=True)
 V0=list(V);S0=['82 '+str(len(V0))+' 44982',' '.join(map(str,Pr[:247]))]
 for z in V0:S0.append(' '.join(map(str, (len(z),*(q for ix,k in z for q in (len(ix),k,*ix))))))
 y=subprocess.check_output([p/'F148_multilevel_rank_width_prices.run'],input='\n'.join(S0)+'\n',text=True);v,k,n,s,*w=map(int,y.split());B=None
 if k>=0:
    i,perm,L=V[V0[k]];assert v==sum(Pr[sum(w[j]for j in I)]for I in L);B=dict(rank=v,gauge=Best[i],permutation=perm,widths=w,releases=L,leaves=[sum(w[j]for j in I)for I in L])
 O=dict(shape=[12,96,82],scoped_best=B,physical_transfer_after=44753,scope='selected input C gauges incl identity and exact F139 attainer; all orders and all integer width allocations down to zero, any number of levels, fixed uniform A/B and fixed grouping. Exact channel release dimensions and cap96 pinned prices. Arbitrary C gauges with >=3 distinct widths not covered.',gauges=len(Best),rank_release_histograms=len(V),branch_nodes=n,leaves_reached=s,seconds=time.time()-t)
 (p/'F157-R45-ALL-LEVELS-WIDTH-FINITE-C-GAUGES.json').write_text(json.dumps(O,indent=2)+chr(10));print(O,flush=True)
if __name__=='__main__':run()
