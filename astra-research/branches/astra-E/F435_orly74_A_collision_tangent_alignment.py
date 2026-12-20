"""Identify the paired-basis motion and collision-splitting tangent coordinates."""
from flint import fmpq as Q,fmpq_mat as M
from F258_stock_arithmetic_exact_beam import get
from F366_orly74_full_exact_tangent import show,load_sparse
from F40_cross_group_rank_substitution import cols,rows,ys,null
import json
J=json.load(open('F426-ORLY74-FULL-NORMALIZED-EXACT-TANGENT-p2305843009213693951.json'));q,T=get(J['source']);G=[load_sparse(J['tangent'][i],len(J['variables']))for i in J['gauge_extra_tangent_ids']];n=len(G);g,h=33,49
Aids={v:i for i,v in enumerate(map(tuple,J['variables']))};a,b,c=map(len,T[0]);
H=M([[(U[Aids[g,0,i]] if (g,0,i)in Aids else 0)-(U[Aids[h,0,i]] if (h,0,i)in Aids else 0)for U in G]for i in range(a)]);
print('split A difference rank',H.rank(),'support',[i for i in range(n)if any(cols(H,[i]).entries())],flush=True)
N=null(H);K=N.ncols();S=[M(len(G[0]),n,[G[j][i]for i in range(len(G[0]))for j in range(n)])*N];
flips=[]
for i,j in [(g,h),(h,g)]:
 assert T[i][0]==T[j][0]
 k=next(u for u,w in enumerate(T[j][2])if w);controls=[Q(0)]*len(J['variables']);
 for l in range(c):
   if (j,2,l)in Aids:controls[Aids[j,2,l]]=-T[i][2][l]+T[i][2][k]*T[j][2][l]/T[j][2][k]
 flips.append(controls)
print('early support',[[i for i,u in enumerate(U)if u]for U in G[:2]],'flip support',[[i for i,u in enumerate(U)if u]for U in flips],flush=True)
print('same span',M([*G[:2],*flips]).rank()==2,'column difference basis',ys(H),flush=True)
out=dict(source=J['source'],split_rank=H.rank(),split_matrix=[[str(w)for w in v]for v in H.tolist()],split_pivot_basis=ys(H),collision_preserving_basis=[show(v)for v in S[0].transpose().tolist()],collision_preserving_dimension=K,explicit_pair_GL2_offdiagonal=[show(u)for u in flips],same_first_two_quotient_basis=M([*G[:2],*flips]).rank()==2)
open('F435-ORLY74-A-COLLISION-TANGENT-ALIGNMENT.json','w').write(json.dumps(out,separators=(',',':'))+'\n')
