"""Exact physical old-pole intersections and possible free-B recoveries."""
from flint import fmpq as Q,fmpq_mpoly_ctx,fmpq_mat as M
from F258_stock_arithmetic_exact_beam import get
from F460_orly74_A_locked_extra_coincidences import conv,chart
from F389_orly74_five_chart_affine_deletion import affine
from F382_orly74_mixed_pole_first_saturation_jets import matdyad
from F40_cross_group_rank_substitution import cols,rows,ys
from F395_orly74_pure_C_collision_finite_part_regroup import regroup
from F318_double_axis_crop_full_B_border_completion import put_exact
from itertools import combinations
from collections import Counter
import gzip,json,sys,time,random

def run(depth,reps,quad):
 t=time.perf_counter();J=json.load(gzip.open('F458-ORLY74-A-LOCKED-EXACT-14-DIMENSIONAL-WITNESS.json.gz','rt'));r=json.load(gzip.open('F466-ORLY74-A-LOCKED-EXACT-SYMBOLIC-B.json.gz','rt'));q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);D=fmpq_mpoly_ctx.get(tuple(f'x{i}'for i in range(12)));X=D.gens();Z=D.constant(0)
 imp=lambda R:D.from_dict({tuple(k[:-1]):Q(k[-1])for k in R});F=list(map(imp,r['conditional_den_factors']));AV=conv(J['A_directions']);CV=conv(J['C_directions']);Q0=matdyad(A,C)*M(B);rng=random.Random(480);linear=[j for j,f in enumerate(F)if f.total_degree()==1];non=[j for j,f in enumerate(F)if f.total_degree()>1];assert len(non)==1
 G={};N0=12
 def norm(I):
  if not I:return M(N0,1),M(N0,N0,[int(i==j)for i in range(N0)for j in range(N0)]),tuple()
  A=M([[F[i].derivative(j)(*([0]*N0))for j in range(N0)]for i in I]);B=M(len(I),1,[-F[i](*([0]*N0))for i in I]);P,K=affine(A,B)
  if P is None:return
  L=M([*A.tolist()]);S=tuple(i for i in linear if not F[i](*P.entries())and not any((M(1,N0,[F[i].derivative(j)(*([0]*N0))for j in range(N0)])*K).entries()))
  return P,K,S
 def subst(F,x,K):
  V=[D.constant(x[i])+sum((X[j]*K[i,j]for j in range(K.ncols())if K[i,j]),Z)for i in range(N0)];T=Z
  for I,w in F.to_dict().items():
   X0=D.constant(w)
   for i,z in enumerate(I):
    if z:X0*=V[i]**z
   T+=X0
  return T
 for k in range(min(depth,len(linear))+1):
  for I in combinations(linear,k):
   H=norm(I)
   if H is not None:G.setdefault(H[2],H[:2])
 print('affine strata',len(G),time.perf_counter()-t,flush=True)
 O=[];stats=Counter();seen=set();best=n
 def trial(x):
  nonlocal best
  key=tuple(x)
  if key in seen:return
  S=tuple(j for j,f in enumerate(F)if not f(*x))
  if not S:return
  seen.add(key);A1=chart(A,AV,x[:9]);C1=chart(C,CV,x[9:]);P0=matdyad(A1,C1);G=ys(P0);U=cols(P0,G);I=ys(U.transpose());B1=rows(U,I).inv()*rows(Q0,I)
  rec=dict(poles=S,rank=len(G),target_compatible=(U*B1==Q0))
  stats[len(S),len(G),rec['target_compatible']]+=1
  if rec['target_compatible']:
   T=[[A1[g],v,C1[g]]for g,v in zip(G,B1.tolist(),strict=True)];P1=min((regroup(T,pi,True)for pi in ((0,1,2),(2,0,1),(2,1,0),(1,0,2))),key=len);s=len(P1);assert s<n
   name=f'2x6x8_m{s}_Q_F480-old-pole-{len(seen)}.txt.gz';h=put_exact(q,P1,name);rec.update(physical=s,file=name,sha=h,parameters=list(map(str,x)));print('FOUND',rec,flush=True);best=min(best,s)
  return rec
 for ni,(S,(x,K)) in enumerate(sorted(G.items(),key=lambda z:(len(z[0]),z[0]))):
  H=subst(F[non[0]],x.entries(),K)if quad else None;status=Counter();coins=[Q(i)for i in (0,-1,1,2,-2,3,-3,'1/2','-1/2')]if False else [Q(i)for i in ('0','-1','1','2','-2','3','-3','1/2','-1/2')]
  qs=[];scalar=K.ncols()
  for rep in range(reps):
   u=[rng.choice(coins)for _ in range(scalar)]
   if S:
    R=trial((x+K*M(scalar,1,u)).entries())
    if R:status[str((R['rank'],R['target_compatible']))]+=1
   if H is None:continue
   cand=[j for j in range(scalar)if any(e[j]for e in H.to_dict())]
   for j in cand[:4]:
    v=u+[Q(0)]*(N0-scalar);v[j]=Q(0);b=H(*v);v[j]=Q(1);a=H(*v)-b;v[j]=Q(-1);c=(H(*v)-b+a)/2;a-=c
    from flint import fmpq_poly
    P=fmpq_poly([b,a,c])
    if not P:rt=[u[j]]
    else:rt=[z for z,e in P.roots()]
    for z in rt:
     v[j]=z;T0=(x+K*M(scalar,1,v[:scalar])).entries();assert not F[non[0]](*T0)
     R=trial(T0)
     if R:status[str((R['rank'],R['target_compatible']))]+=1
  O.append(dict(base_poles=S,tests=status));print('stratum',ni,S,status,time.perf_counter()-t,flush=True)
  if ni%10==0 or ni==len(G)-1:
   out=dict(source=J['source'],depth=depth,reps=reps,quadratic=quad,total=len(seen),best=best,stats=[[k,v]for k,v in sorted(stats.items())],details=O,scope='Exact sampled rational old-pole intersections, with complete quadratic roots along the explicitly sampled coordinate-line fibers only. Negative samples are not a full exclusion on a divisor.')
   open(f'F480-ORLY74-OLD-POLE-SCOUT-d{depth}-r{reps}-q{quad}.json','w').write(json.dumps(out,separators=(',',':'),default=int)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
