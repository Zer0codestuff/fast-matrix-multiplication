"""Exact A-collision simultaneous controls, the fixed common dyad quotient."""
from flint import fmpq as Q,fmpq_mat as M,fmpq_mpoly_ctx
from F258_stock_arithmetic_exact_beam import get
from F389_orly74_five_chart_affine_deletion import affine
from F384_orly74_pure_C_shift_transport_scout import purec
from F40_cross_group_rank_substitution import cols,rows,ys,null
from F382_orly74_mixed_pole_first_saturation_jets import matdyad
import json,gzip,itertools

def flat(a,b):return [x*y for x in a for y in b]
def run():
 src='F411-ORLY74-EXACT-10-PARAMETER-CHART-carrier1.json.gz';J=json.load(gzip.open(src,'rt'));q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=map(len,T[0]);g,h=33,49
 W=[[[Q(w)for w in V]for V in U]for U in J['A_directions']];d=len(W)
 U,V=[M([[R[t][i]for R in W]for i in range(a)])for t in (g,h)];x,N=affine(U-V,M(a,1,[u-v for u,v in zip(A[h],A[g],strict=True)]));k=N.ncols()
 A0=[[v+sum(x[i,0]*R[t][j]for i,R in enumerate(W))for j,v in enumerate(S)]for t,S in enumerate(A)]
 Ad=[[[sum(N[i,j]*R[t][l]for i,R in enumerate(W))for l in range(a)]for t in range(n)]for j in range(k)]
 Zd=purec('F365-ORLY74-FIXED-C-NONLINEAR-RATIONAL-ARCS-k30-p2305843009213693951.json',C)
 assert A0[g]==A0[h] and all(U[g]==U[h]for U in Ad)
 goal=matdyad(A,C)*M(B)
 D=[[flat(U[t],V[t])for U,V in itertools.product([A0,*Ad],[C,*Zd])]for t in range(n)]
 allrows=[list(r)for i,H in enumerate(D)if i not in (g,h)for r in H if any(r)]
 R=M(allrows);H=null(R).transpose();L=H*goal
 W0={t:(H*M(D[t]).transpose())for t in (g,h)}
 print('ambient',R.rank(),'output-residual',L.rank(),'pair-carriers',[(t,W0[t].rank())for t in (g,h)],flush=True)
 out=dict(source=src,rank_always_untouched_span=R.rank(),map_target_residual=L.rank(),pair_rank=[W0[t].rank()for t in (g,h)],left=N.ncols(),right=len(Zd),ordered_pair=[g,h],annihilators=[[str(w)for w in v]for v in H.tolist()],parameter_point=[str(v)for v in x.entries()],parameter_basis=[[str(w)for w in v]for v in N.tolist()]);open('F419-ORLY74-A-COLLISION-FIXED-QUOTIENT.json','w').write(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':run()
