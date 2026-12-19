"""Simultaneous codim-two carrier constraints for rank-one prices."""
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
import json,time,sys
from flint import fmpq_mat
from sympy import symbols,groebner,Rational,expand
from F123_r45_exact_singleton_atlas import spaces
from F40_cross_group_rank_substitution import cols,rows,sha,null
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
from F124_modular_pencil_price_floor import rowbasis,linear
from F137_paired_codim_two_pencils import det2,det3
p=Path(__file__).parent
def test(A,B,W):
 assert len(A)==len(B)==2
 w=[[Rational(str(x))for x in row]for row in W.tolist()];d=W.nrows();z=symbols('j');t,u=symbols('t u');J=[]
 for ix,iy in product(range(2),repeat=2):
   P=[]
   for T,i,a in [(A,ix,t),(B,iy,u)]:
      Z=[[[Rational(str(x))for x in row]for row in M.tolist()]for M in T]
      if i:P.extend(Z[1]);continue
      P.extend([[x+a*y for x,y in zip(r,s,strict=True)]for r,s in zip(*Z,strict=True)])
   P=[r for r in P if any(r)];Q=[tuple(expand(sum(a*b for a,b in zip(z,t,strict=True)))for t in zip(*w,strict=True))for z in P]
   D2={det2(*Q[i],*Q[j])for i,j in combinations(range(len(P)),2)}-{0};D1={x for T in Q for x in T}-{0}
   I2={det3(P,a,b)for a in combinations(range(len(P)),3)for b in combinations(range(d),3)}-{0}
   I1={det2(P[i][a],P[i][b],P[j][a],P[j][b])for i,j in combinations(range(len(P)),2)for a,b in combinations(range(d),2)}-{0}
   out=dict(patch=[ix,iy],cases=[])
   for I,D,k in ((I1,D1,1),(I2,D2,2)):
      G=groebner(sorted(I,key=str),t,u,domain='QQ');G0=[str(v.as_expr()) for v in G.polys]
      M={G.reduce(z0)[1]for z0 in D}-{0};M0=[]
      for r in sorted(M,key=str):
         H=groebner([*[v.as_expr()for v in G.polys],1-z*r],t,u,z,domain='QQ');G1=[str(v.as_expr())for v in H.polys];M0.append((str(r),G1))
      q0=dict(carrier_dim=k,groebner=G0,saturated_projection_nonzero_patches=M0,exact_empty=all(v==['1']for _,v in M0));out['cases'].append(q0)
   J.append(out)
 return all(x['exact_empty'] for q in J for x in q['cases']),J

def run(r):
 F=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'];H=[z for z in F if z['source']['ordinary_orientation']==0 and len(z['source']['cut'])==r];assert H;Z=H[0]['source'];q=tuple(Z['shape']);file=Z['source'];DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};A=[tuple(C(V.tolist())for V in W)for W in outer_read(q,DB[file])];assert check_q(q,A);S=[next(x for x in U[0].entries()if x)for U in A];G0=Z.get('group_tags')or Z['groups'];idx=[i for i,G in enumerate(G0)if len(G)==1];T=[G0[i][0]for i in idx];NG=[G for G in G0 if len(G)>1];ig=[i for i,G in enumerate(G0)if len(G)>1];d=q[2];t=time.perf_counter();P=table();L,X,LB=spaces([A[k][1]for k in T],d,d-r);RR,Y,RB=spaces([A[k][2].transpose()for k in T],d,d-r)
 C0=json.loads((p/f'F137-R45-PAIRED-CODIM-TWO-PRICE-FLOOR-r{r}.json').read_text());Prior={(z['left'],z['right']):z for z in C0['profile_floors']};J=[];cuts=[]
 for W in H:
   a,b,lo,hi=W['params'];cuts.append([[P[tuple(sorted((a,b,k*lo+m*hi)))]for m in range(k+1)]for k in map(len,G0)])
 for (i,j),z in Prior.items():
   x,y=X[i],Y[j];mask=LB[i]|RB[j];low=z['prior'];floor=z['prices'][:];cert=[]
   if sorted([x.ncols(),y.ncols()])!=[r,r+2] or all(a>=b['old']for a,b in zip(floor,H,strict=True)):
     J.append(dict(left=i,right=j,ambient_dims=z['ambient_dims'],prices=floor,prior=z['prices'],cert=cert));continue
   LL=[];side=x.ncols()==r;crop=2;dim=r+crop;Off=[sum(cuts[k][g][1-((mask>>idx.index(g))&1)]for g in idx)for k in range(len(H))]
   w=null(x.transpose()*y if side else y.transpose()*x)
   assert w.ncols()==2
   for G in NG:
      if side:
         B=[S[k]*(A[k][1]*x) for k in G];T=[A[k][2].transpose()*y for k in G]
      else:
         B=[S[k]*(y.transpose()*A[k][2]) for k in G];T=[A[k][1]*x for k in G]
      R0=rowbasis(fmpq_mat([U.entries()for U in B]).transpose());G=linear(T,R0);E0=rowbasis(fmpq_mat([M.entries()for M in G])) if G else fmpq_mat(0,0)
      D0=[fmpq_mat([list(l[k:k+dim])for k in range(0,len(l),dim)])for l in E0.tolist()];LL.append(D0)
   Q=z['closed_rankone_chart_certificates'];K=set();base=[]
   for s,(G,P0) in enumerate(zip(LL,NG,strict=True)):
      base.append(1 if Q[s]['arbitrary']or Q[s].get('line_compatible') else 2);K.update(tuple(tuple(v)for v in h)for h in Q[s]['choices'])
   bad={}
   for a,b in combinations(range(len(LL)),2):
      if len(LL[a])!=2 or len(LL[b])!=2:continue
      no,C0=test(LL[a],LL[b],w);bad[a,b]=no
      cert.append(dict(groups=[ig[a],ig[b]],irreducible_pair_forbidden=no,charts=C0))
   cc=[10**50]*len(H);profiles=[]
   admiss=[i for i,x in enumerate(base)if x==1]
   for sz in range(len(admiss)+1):
    for A0 in combinations(admiss,sz):
     if any(bad.get((x,y),False)for x,y in combinations(A0,2)):continue
     rp=[1 if a in A0 else 2 for a in range(len(LL))]
     V=[sum(V[ig[s]][h]for s,h in enumerate(rp))+o for V,o in zip(cuts,Off,strict=True)];cc=[min(u,w)for u,w in zip(cc,V,strict=True)];profiles.append(dict(allocated_rank1_groups=[ig[a]for a in A0],prices=V))
   for K0 in sorted(K):
      Z0=null(C(K0));RR=[rowbasis(fmpq_mat([(M*Z0).entries()for M in G])).nrows()if G else 0 for G in LL]
      S0=[sum(C0[g][RR[k]]for k,g in enumerate(ig))+O for C0,O in zip(cuts,Off,strict=True)]
      cc=[min(a,b)for a,b in zip(cc,S0,strict=True)]
   cc=[min(H[k]['old'],max(a,b))for k,(a,b) in enumerate(zip(floor,cc,strict=True))]
   print(i,j,z['prices'],'->',cc,'forbidden',[(ig[a],ig[b])for (a,b),x in bad.items()if x],flush=True)
   J.append(dict(left=i,right=j,ambient_dims=z['ambient_dims'],prices=cc,prior=z['prices'],null_pairing_vector=sha(w),closed_rankone_pair_certificates=cert,remaining_groups=profiles))
 out=dict(r=r,source=file,outer_exact=(q[0]*q[1]*q[2])**2,exact_ambient_pair_count=len(J),fixtures=[dict(shape=z['actual_shape'],after=z['rank'],floor=min(v['prices'][k]for v in J),exact_same_width_only=True,prior_lit=z['old'])for k,z in enumerate(H)],profile_floors=J,seconds=time.perf_counter()-t,scope='Rigorous all-GL_Q fixed-width catalogue price lower. Remaining fixed-side codim-two cells split by simultaneous coefficient pencils for effective rank2 groups. Rank-one and rank-two shared carrier cases are tested separately over each of four projective charts; saturation at each required nonzero pairing minor certifies impossible patterns via unit Groebner ideal. Unresolved pairs remain admitted, and finite rank3 source choices are replayed. Exact rational zero strata pre-bounded. No global rank lower.')
 (p/f'F138-R45-JOINT-TWO-PENCIL-PRICE-FLOOR-r{r}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v if k!='profile_floors'else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
