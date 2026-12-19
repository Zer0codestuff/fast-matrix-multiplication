"""Finite exact shared-half receiver atlas over every literal r45 cutoff at the selected ranks."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json,time,sys
from flint import fmpq_mat
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,sha,replay,try_column
from F141_post_nongauge_transfer_search import incidence_dirs
from F149_shared_half_independent_receivers import kron
from F98_exceptional_receiver_cancel import E
p=Path(__file__).parent

def collect(M,U,sz):
 t=time.perf_counter();before=[z.rank()for z in M];F0=Counter();N0=len(M);moves=[];unique=set()
 for side in range(2):
   H=M if not side else [A.transpose()for A in M];P=[rankfactor(h)for h in H];dims=[L.ncols()for L,R in P];AN=[null(L.transpose()).transpose()for L,R in P];nr=H[0].ncols();Ar=[[U[i,g]for i in range(U.nrows())]for g in range(N0)];n0=U.nrows()*nr
   full=[[kron(A,b)+[0]for b in E(nr).tolist()]for A in Ar];span=[[kron(A,b)+[0]for b in R.tolist()]for A,(L,R) in zip(Ar,P,strict=True)];zero=[0]*n0+[1];goal=fmpq_mat([[x]for x in zero])
   for pi,(L,R) in enumerate(P):
      r=dims[pi]
      if not r:continue
      D=incidence_dirs([A*L for A in AN],r)
      for x,fit in D:
         Y=L*x;rho=[kron([-a for a in Ar[pi]],v)+[x[k,0]]for k,v in enumerate(R.tolist())];li=[(pi,i,-1)for i in range(r)]
         for extra in [None]+[g for g in range(N0)if g!=pi and not fit>>g&1 and sz[g]!=sz[pi] and dims[g]<4]:
           Z=rho[:];tag=li[:]
           for g in range(N0):
              if g==pi:continue
              use=bool(fit>>g&1)or g==extra;J=full[g] if use else span[g]
              Z.extend(J);tag.extend((g,j,int(use))for j in range(len(J)))
           K=fmpq_mat(list(zip(*Z,strict=True)));z=try_column(K,goal);F0['tries']+=1
           if z is None:continue
           F0['feasible']+=1;res={};actual={};corr={}
           for i,w in z:
              g,j,typ=tag[i]
              T=rows(R,[j]) if g==pi else rows(E(nr),[j]) if typ else rows(P[g][1],[j]);
              corr[g]=corr.get(g,fmpq_mat(1,nr))+w*T
           assert pi in corr
           for g,D0 in corr.items():
              K0=Y*D0;res[g]=H[g]+K0 if g!=pi else H[g]-K0;actual[g]=res[g]if not side else res[g].transpose()
           assert res[pi].rank()==r-1
           D0=M.copy()
           for g,A in actual.items():D0[g]=A
           after=tuple(A.rank()for A in D0);key=tuple(sorted(Counter(zip(sz,after,strict=True)).items()));
           if key in unique or list(after)==before:continue
           unique.add(key);replay(U,M,D0)
           moves.append(dict(before=before,after=after,side=side,pivot=pi,left=sha(Y),independent_rows={str(g):sha(v)for g,v in corr.items()},rank_changes=[(g,dims[g],D0[g].rank())for g in corr],matrix_changes={str(g):sha(D0[g]-M[g])for g in corr}))
 return moves,F0
def run():
 J=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'][0];X=J['source'];Q=tuple(X['shape']);assert Q==(2,4,7)and X['ordinary_orientation']==0;File=X['source'];S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T0=outer_read(Q,S0);T=[tuple(C(V.tolist())for V in U)for U in T0];assert check_q(Q,T);W=[next(x for x in z[0].entries()if x)for z in T];N=[Z[0]/W[i]for i,Z in enumerate(T)]
 D=[];t0=time.perf_counter();G=X['group_tags'];sz=tuple(map(len,G));n=len(G);UA=fmpq_mat([[N[x[0]].entries()[j] for x in G]for j in range(Q[0]*Q[1])])
 ranks=list(map(int,sys.argv[1:]));out=p/f'F175-R45-INDEPENDENT-RECEIVER-ATLAS-r{"".join(map(str,ranks))}.json'
 for r in ranks:
  for cut in combinations(range(7),r):
    M=[];dim=Q[1]*r,Q[0]*r
    for g in G:
      U=fmpq_mat(*dim)
      for ix in g:
         a=cols(T[ix][1],cut).entries();b=rows(T[ix][2],cut).entries();U+=fmpq_mat([[W[ix]*x*y for y in b]for x in a])
      M.append(U)
    Z,O=collect(M,UA,sz);print(r,cut,'moves',len(Z),'rank loss',max([sum(z['before'])-sum(z['after'])for z in Z]+[0]),O,time.perf_counter()-t0,flush=True)
    D.append(dict(cut=cut,group_tags=G,sizes=sz,shape=Q,source=File,count=len(Z),moves=Z,counts=O));out.write_text(json.dumps(dict(records=D,total=len(D),scope='Exact fixed-pivot rank1 common-half reassignments with independent other half per recipient, at most one priced larger/smaller-size-class rise, and finite incidence directions. A single exact linear witness per branch. No complete gauge or nonlinear rank claim.'),indent=2)+chr(10))
if __name__=='__main__':run()
