"""Transfer cancellation across exact public low-arity catalog charts, with unit channel cost."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter,defaultdict
from flint import fmpq_mat
import json,sys,time
from F98_exceptional_receiver_cancel import search,circuits
from F68_block_channel_transfer_scout import check_q
from F40_cross_group_rank_substitution import cols,rows
from F33_p7_pencil_atlas import C
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
p=Path(__file__).parent

def run(nc):
 J=json.loads((p/'F03-OUTER-COMMON-GROUPING-cap96-mode0.json').read_text());A=[z for z in J['sources']if any(len(g)>=3 for s,g in z['groups'])];DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};O=[];X0=Counter();N=0;tm=time.perf_counter()
 for S in A[:nc]:
   q=tuple(S['shape']);A=[tuple(C(X.tolist())for X in V)for V in outer_read(q,DB[S['file']])];assert check_q(q,A)
   for h in range(3):
      Q=q[h:]+q[:h];X=[V[h:]+V[:h]for V in A];H=defaultdict(list);W=[]
      for i,(V,_,__)in enumerate(X):
          z=next(u for u in V.entries()if u);W.append(z);H[tuple((V/z).entries())].append(i)
      G=list(H.values());U=fmpq_mat([[k[i]for k in H]for i in range(Q[0]*Q[1])]);Rel=[(i,Z)for i,Z in circuits(U,4)if len(G[i])>=1 and any(len(G[j])>=1 for j,c in Z)]
      if not Rel:continue
      price=[list(range(len(g)+5))for g in G]
      for r in (Q[2],):
        for K in combinations(range(Q[2]),r):
          M=[]
          for g in G:
             T=fmpq_mat(Q[1]*r,r*Q[0]);
             for i in g:
               B=cols(X[i][1],list(K)).entries();C0=rows(X[i][2],list(K)).entries();T+=fmpq_mat([[W[i]*x*y for y in C0]for x in B]);
             M.append(T)
          N+=1;valid=[(i,Z)for i,Z in Rel if M[i].rank()and any(M[j].rank()for j,c in Z)];LL=[fmpq_mat(0,M[0].nrows())for g in G];RR=[fmpq_mat(0,M[0].ncols())for g in G]
          w,z=search(M,U,price,(LL,RR),valid);X0+=z
          if w is not None:
             O.append(dict(source=S['file'],shape=Q,ordinary_orientation=h,cut=K,group_tags=G,move=w));print('positive',S['file'],Q,K,w['old'],w['rank'],flush=True)
   print('scanned',S['file'],'cases',N,'wins',len(O),'secs',time.perf_counter()-tm,flush=True)
   J=dict(sources=nc,fixtures=N,stats=X0,wins=O,seconds=time.perf_counter()-tm,scope='full outer tensor, all coordinates; exact transfer with complete designated receiver cancellation on tested circuits; not a priority claim');(p/f'F108-PUBLIC-FULL-BAND-RANK-SEARCH-n{nc}.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
