"""Recombination by common-half or whole-pivot transfer at a genuinely A-split c411 witness."""
from collections import defaultdict, Counter
from itertools import permutations
from fractions import Fraction
from flint import fmpq_mat
from F258_stock_arithmetic_exact_beam import get
from F176_full_tensor_nine_columns_cross_group import unpack,shape_back
from F68_block_channel_transfer_scout import check_q
from compose_E20_exact_rectangular import pack,permute
from F191_rank_one_transfer_conservation_quotient import search as fast
from F201_whole_pivot_pencil_transfers import solve
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
import json,time,sys

def run(name,mode,cap):
 tt=time.perf_counter();q,T=get(name);Q,Z=pack(q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(a)if w}for a in U))for U in T]);T=unpack(Q,Z);assert check_q(Q,T)
 best=63;out=[]
 for h in range(3):
    Q=q[h:]+q[:h];TT=[U[h:]+U[:h]for U in T];S=[next(w for w in U[0].entries()if w)for U in TT];F=[U[0]/s for U,s in zip(TT,S,strict=True)]
    G=defaultdict(list)
    for i,W in enumerate(F):G[tuple(W.entries())].append(i)
    groups=list(G.values());a,b,c=[Q[j]*Q[(j+1)%3]for j in range(3)]
    A=fmpq_mat([[F[g[0]].entries()[i]for g in groups]for i in range(a)]);M=[]
    for g in groups:
       D=fmpq_mat(b,c)
       for i in g:D+=fmpq_mat([[S[i]*x*y for y in TT[i][2].entries()]for x in TT[i][1].entries()])
       M.append(D)
    P0=[list(range(min(b,c)+1))for _ in M]
    if mode=='whole':W,X=solve(M,A,P0,cap)
    else:W,X=fast(M,A,P0,1,2)
    row=dict(source=name,mode=mode,orientation=Q,statistics=X,groups=len(M),group_sizes=Counter(map(len,groups)))
    if W:
       N,U=W;Q0,Z=shape_back(Q,N,groups,F);p0=next(i for i in permutations(range(3))if tuple(Q0[j]for j in i)==q);Q0,Z=permute((Q0,Z),p0);assert check_q(Q0,unpack(Q0,Z))
       if len(Z)<best:
          best=len(Z);dest=f'3x3x9_m{best}_Q_F283-{mode}-split-cross-group.txt.gz';row.update(witness=U,archive=dest,raw_sha=put(p/dest,Q0,best,iter(Z)))
    out.append(row); print(mode,h,'groups',len(M),'best',best,time.perf_counter()-tt,flush=True)
    (p/f'F283-C411-SPLIT-{mode}-CROSS-GROUP-EXACT.json').write_text(json.dumps(dict(records=out,best=best,scope='Retargeted exactly to the split t=1 c411 source; finite same-model whole-pivot or shared-half linear transfers, not a global rank result.'),indent=2,default=str)+'\n')
if __name__=='__main__':run(sys.argv[1],sys.argv[2],int(sys.argv[3]))
