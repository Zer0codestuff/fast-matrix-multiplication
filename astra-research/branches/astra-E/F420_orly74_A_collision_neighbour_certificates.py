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
 result=[]
 for t in range(n):
   if t in (g,h):continue
   R=M([list(r)for i,H0 in enumerate(D)if i not in (g,h,t)for r in H0 if any(r)])
   Hr=null(R).transpose();P=Hr*goal
   rt=P.rank()
   result.append([t,R.rank(),rt])
 # C membership by passing to each C variable shared with varied g, or independent.
 ctx=fmpq_mpoly_ctx.get(('z0','z1','z2'));z=ctx.gens();zero=ctx.constant(0)
 Cp=[[ctx.constant(v)+sum((x*U[t][i]for x,U in zip(z,Zd,strict=True)if U[t][i]),zero)for i,v in enumerate(S)]for t,S in enumerate(C)]
 # Test consistency of span inclusion via minors at all rational values:
 # first use constant-minor, then linear subset Gaussian row combinations;
 # remaining constraints are degree <=2, recorded for exact eliminator.
 Rc=[]
 for t in range(n):
   if t in (g,h):continue
   m=[]
   for i,j,k in itertools.combinations(range(c),3):
     A0,B0,C0=Cp[g],Cp[h],Cp[t]
     u=A0[i]*(B0[j]*C0[k]-B0[k]*C0[j])-A0[j]*(B0[i]*C0[k]-B0[k]*C0[i])+A0[k]*(B0[i]*C0[j]-B0[j]*C0[i])
     if u:m.append(u)
   E=list(dict.fromkeys(tuple(sorted(w.to_dict().items()))for w in m));E=[ctx.from_dict(dict(w))for w in E]
   if any(w.total_degree()==0 for w in E):Rc.append([t,'constant incompatible minor']);continue
   mon=sorted(set(e for w in E for e in w.to_dict()));R=M([[w.to_dict().get(e,0)for e in mon]for w in E]);q0=(0,)*3
   if q0 in mon and R.rank()>cols(R,[i for i,e in enumerate(mon)if e!=q0]).rank():Rc.append([t,'constant in minor ideal linear span']);continue
   Rc.append([t,[[[*map(int,e),str(v)]for e,v in sorted(w.to_dict().items())]for w in E]])
 out=dict(source=src,rank_always_untouched_span=105,output_residual_rank=2,ordered_pair=[g,h],B_outside_certificates=result,C_outside_certificates=Rc,scope='B neighbor rejects if target residual >2 after all monomial columns of unaffected 71 slots; C neighbor rejects constant 3-minor or constant in exact linear span of all 3-minors.')
 print('B unresolved:',[x for x in result if x[-1]<3]); print('C unresolved:',[x for x in Rc if not isinstance(x[1],str)]);open('F420-ORLY74-A-COLLISION-NEIGHBOUR-CERTIFICATES.json','w').write(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':run()
