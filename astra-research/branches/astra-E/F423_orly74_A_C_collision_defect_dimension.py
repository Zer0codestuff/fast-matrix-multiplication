"""Simultaneous A+two C neighbour specializations, exact Schur and tensor replay."""
from flint import fmpq as Q,fmpq_mat as M
from F258_stock_arithmetic_exact_beam import get
from F384_orly74_pure_C_shift_transport_scout import purec
from F40_cross_group_rank_substitution import cols,rows,ys
from F382_orly74_mixed_pole_first_saturation_jets import matdyad
from F395_orly74_pure_C_collision_finite_part_regroup import regroup
from F318_double_axis_crop_full_B_border_completion import put_exact
from F299_stock_268_oblique_crop_completion import canonical
from random import Random
import json,gzip,itertools

def run():
 J=json.load(gzip.open('F411-ORLY74-EXACT-10-PARAMETER-CHART-carrier1.json.gz','rt'));V=json.load(open('F419-ORLY74-A-COLLISION-FIXED-QUOTIENT.json'));q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=map(len,T[0]);g,h=33,49
 W=[[[Q(w)for w in V]for V in U]for U in J['A_directions']];d=len(W)
 x=list(map(Q,V['parameter_point']));N=M([list(map(Q,v))for v in V['parameter_basis']]);I=J['known_pivots'];U=purec('F365-ORLY74-FIXED-C-NONLINEAR-RATIONAL-ARCS-k30-p2305843009213693951.json',C);goal=matdyad(A,C)*M(B)
 rng=Random(422);stats={};archives=[]
 for i in range(2003):
   v=[Q(s)for s in ('1','-1','1/2','-1/2','2','-2','0')]
   if i==0:zz=[Q(w)for w in ('5','-1/2','2','-2','-1/2','1/2','1')]
   else:zz=None
   if zz is None:
      tt=[rng.choice(v)for k in range(N.ncols())];zz=[t+sum(N[r,j]*u for j,u in enumerate(tt))for r,t in enumerate(x)]
   z=[rng.choice(v),rng.choice(v),Q(1)]if i else [Q(0),Q(0),Q(1)]
   A1=[[a0+sum(h0*R[t][k]for R,h0 in zip(W,zz,strict=True)if h0)for k,a0 in enumerate(S)]for t,S in enumerate(A)]
   C1=[[c0+sum(h0*R[t][k]for R,h0 in zip(U,z,strict=True)if h0)for k,c0 in enumerate(S)]for t,S in enumerate(C)]
   Cg,Ch=C1[g],C1[h]
   assert A1[g]==A1[h] and M([Cg,Ch,C1[5],C1[61]]).rank()==2
   B0=matdyad(A1,C1);Hr=ys(B0);V0=cols(B0,Hr);Y=ys(V0.transpose());Z=rows(V0,Y).inv()*rows(goal,Y)
   ok=V0*Z==goal
   dres=(goal-V0*Z).rank();key=(len(Hr),dres);stats[str(key)]=stats.get(str(key),0)+1
   if dres+len(Hr)<74 and str(key) not in [w[0]for w in archives]:
      rec=[str(key),list(map(str,zz)),list(map(str,z))];archives.append(rec);print("RESCUE CANDIDATE",rec,flush=True)
   if not ok:continue
   Q0=regroup([[A1[t],v,C1[t]]for t,v in zip(Hr,Z.tolist(),strict=True)],(0,1,2))
   if len(archives)<3 or len(Q0)<74:
      file=f'2x6x8_m{len(Q0)}_Q_F422-A-C-neighbour-{len(archives)}.txt.gz';sh=put_exact(q,Q0,file);archives.append(dict(file=file,sha=sh,rank_bound=len(Q0),A=list(map(str,zz)),C=list(map(str,z))));print('verified',archives[-1],flush=True)
 out=dict(stats=stats,archives=archives,scope='Finite exact 4D A-pair collision samples with exact z3=1 C incidences. Checks full target at every node.')
 print(out,flush=True);open('F423-ORLY74-A-C-COLLISION-DEFECT-DIMENSION.json','w').write(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':run()
