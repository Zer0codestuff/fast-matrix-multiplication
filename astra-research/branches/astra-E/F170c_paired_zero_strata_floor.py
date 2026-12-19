"""Refine modular Grassmann floors by all exact paired rank-zero strata first."""
from pathlib import Path
from itertools import product,combinations
from math import lcm
import json,time,sys
from flint import fmpq_mat
from F123_r45_exact_singleton_atlas import spaces
from F40_cross_group_rank_substitution import cols,rows,sha,null
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
from F124_modular_pencil_price_floor import rowbasis,linear
from F120_exact_singleton_kill_cover import pair,matrix
from F126_fixed_side_modular_closure import min_fixed
p=Path(__file__).parent
def run(r):
 F=json.loads((p/'F151-EXTENDED-CUMULATIVE-PORTFOLIO-cap96.json').read_text())['results'];H=[z for z in F if z['actual_shape']==[12,84,78] and z['source']['ordinary_orientation']==0 and len(z['source']['cut'])==r];assert H;Z=H[0]['source'];q=tuple(Z['shape']);file=Z['source'];DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};A=[tuple(C(V.tolist())for V in W)for W in outer_read(q,DB[file])];assert check_q(q,A);S=[next(x for x in U[0].entries()if x)for U in A];G0=Z.get('group_tags')or Z['groups'];idx=[i for i,G in enumerate(G0)if len(G)==1];T=[G0[i][0]for i in idx];NG=[G for G in G0 if len(G)>1];ig=[i for i,G in enumerate(G0)if len(G)>1];d=q[2];t=time.perf_counter();P=table();L,X,LB=spaces([A[k][1]for k in T],d,d-r);R,Y,RB=spaces([A[k][2].transpose()for k in T],d,d-r)
 C0=json.loads((p/f'F170b-R45-MODULAR-GRASSMANN-PRICE-FLOOR-r{r}.json').read_text());Prior={(z['left'],z['right']):z for z in C0['profile_floors']};J=[];cuts=[]
 for W in H:
   a,b,lo,hi=W['params'];cuts.append([[P[tuple(sorted((a,b,k*lo+m*hi)))]for m in range(k+1)]for k in map(len,G0)])
 for (i,j),z in Prior.items():
   x,y=X[i],Y[j];mask=LB[i]|RB[j];low=z['prior'];floor=z['prices'][:];cert=[]
   if min(x.ncols(),y.ncols())!=r or all(a>b['rank']for a,b in zip(floor,H,strict=True)):
     J.append(dict(left=i,right=j,ambient_dims=z['ambient_dims'],prices=floor,prior=z['prices'],cert=cert));continue
   LL=[];side=x.ncols()==r;crop=(y.ncols() if side else x.ncols())-r;dim=r+crop;Off=[sum(cuts[k][g][1-((mask>>idx.index(g))&1)]for g in idx)for k in range(len(H))]
   for G in NG:
      if side:
         B=[S[k]*(A[k][1]*x) for k in G];T=[A[k][2].transpose()*y for k in G]
      else:
         B=[S[k]*(y.transpose()*A[k][2]) for k in G];T=[A[k][1]*x for k in G]
      R0=rowbasis(fmpq_mat([U.entries()for U in B]).transpose());LL.append(linear(T,R0))
   exact=None;cc=[10**50]*len(H)
   for sel in range(1<<len(NG)):
      V=[v for i0,G in enumerate(LL) if sel>>i0&1 for M in G for v in M.tolist()];T0=fmpq_mat(V)if V else fmpq_mat(0,dim);K=null(T0);e=K.ncols()
      if e<r:continue
      X0=x if side else x*K;Y0=y*K if side else y
      pair0=pair(X0,Y0,r)
      if pair0 is None:continue
      LL0=[[U*K for U in G]for G in LL]
      if any(any(K0.entries())for s,G in enumerate(LL0) if sel>>s&1 for K0 in G):raise AssertionError
      # Saturated rational rank-zero set; rank >=1 elsewhere. A group that is always zero in ambient forces inclusion.
      if any(not any(any(M.entries())for M in G)for s,G in enumerate(LL0)if not (sel>>s&1)):continue
      Pr=[[([cuts[k][g][0]]*(len(NG[s])+1) if sel>>s&1 else [cuts[k][g][max(1,l)]for l in range(len(NG[s])+1)]) for s,g in enumerate(ig)]for k in range(len(H))]
      V0=[max(f,sum(B[0]for B in C0)+a)for f,C0,a in zip(floor,Pr,Off,strict=True)];fin=[]
      for P0 in (2,3,5,7):
        if all(a>b['rank']for a,b in zip(V0,H,strict=True)):break
        PP=min_fixed(LL0,Pr,e-r,P0)
        if PP is None:continue
        Q=[x+y for x,y in zip(PP['minimum'],Off,strict=True)];V0=[max(a,b)for a,b in zip(V0,Q,strict=True)]
        fin.append(dict(prime=P0,ambient_crop=e-r,with_singletons=Q,**PP))
        for cand in PP['attaining']:
          U=cand['K']
          for shift in range(3):
            MM=fmpq_mat([[k if shift==0 or (shift==1 and k<=P0//2) or (shift==2 and k<=1) else k-P0 for k in w]for w in U]) if U else fmpq_mat(0,e)
            X1=X0 if side else X0*null(MM);Y1=Y0*null(MM) if side else Y0;pa=pair(X1,Y1,r)
            if pa is None:continue
            u,v=pa;M=matrix(A,u,v,G0,S);w=[m.rank()for m in M];prices=[sum(B[a]for a,B in zip(w,C,strict=True))for C in cuts]
            if exact is None or prices<exact['prices']:
               K0=null(v);Gauge=fmpq_mat([l+r for l,r in zip(u.tolist(),K0.tolist(),strict=True)])
               exact=dict(prices=prices,gauge=sha(Gauge),C_wide=list(range(r)),profile=w)
      cc=[min(a,b)for a,b in zip(cc,V0,strict=True)]
      cert.append(dict(zero_set=sel,ambient_relative_basis=sha(K),floor=V0,primes=fin))
   z0=dict(left=i,right=j,ambient_dims=z['ambient_dims'],prices=cc,prior=z['prices'],side_fixed='X'if side else 'Y',cert=cert,exact_lift=exact);J.append(z0)
   print(i,j,z['ambient_dims'],z['prices'],'->',cc,'lift',[*exact['prices']]if exact else None,flush=True)
 J.sort(key=lambda t:(t['prices'],t['left'],t['right']))
 out=dict(r=r,source=file,outer_exact=(q[0]*q[1]*q[2])**2,exact_ambient_pair_count=len(J),fixtures=[dict(shape=z['actual_shape'],after=z['rank'],floor=min(v['prices'][k]for v in J),exact_same_width_only=True,prior_lit=z['old'])for k,z in enumerate(H)],profile_floors=J,seconds=time.perf_counter()-t,scope='Rigorous all-GL_Q fixed-width catalogue price lower. Fixed-side cells split according to exact rational pattern of fully zero multi-term groups, solved by linear equations and perfect pairing rank. Residual groups are known rank at least 1, then utilize simultaneous finite-field modular lower in a possibly smaller ambient subspace. Every original rational pair occurs in some exact rank-zero stratum, and modular pairing is deliberately not required. No global rank lower.')
 (p/f'F170c-R45-PAIRED-ZERO-STRATA-PRICE-FLOOR-r{r}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v if k!='profile_floors'else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
