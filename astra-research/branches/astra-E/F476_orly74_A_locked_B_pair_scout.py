"""Regular-chart AB/BC pair coalescence scout with symbolic B unit-coordinate exclusions."""
from flint import fmpq as Q,fmpq_mpoly_ctx,fmpq_mat as M
from F460_orly74_A_locked_extra_coincidences import loci,conv,chart,trial
from F461_orly74_A_locked_matched_collision_universal_span import dedup
from F258_stock_arithmetic_exact_beam import get
from F382_orly74_mixed_pole_first_saturation_jets import matdyad
from F40_cross_group_rank_substitution import cols,rows,ys
from F395_orly74_pure_C_collision_finite_part_regroup import regroup
from F318_double_axis_crop_full_B_border_completion import put_exact
from itertools import combinations
from collections import Counter
import gzip,json,time,random,sys

def run():
 t=time.perf_counter();J=json.load(gzip.open('F458-ORLY74-A-LOCKED-EXACT-14-DIMENSIONAL-WITNESS.json.gz','rt'));r=json.load(gzip.open('F466-ORLY74-A-LOCKED-EXACT-SYMBOLIC-B.json.gz','rt'));q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);D=fmpq_mpoly_ctx.get(tuple(f'x{i}'for i in range(12)))
 imp=lambda Z:D.from_dict({tuple(k[:-1]):Q(k[-1])for k in Z})
 F=list(map(imp,r['conditional_den_factors']));AV=conv(J['A_directions']);CV=conv(J['C_directions']);Q0=matdyad(A,C)*M(B)
 O=[]
 def units(p,allowed=F):
  if not p:return False
  for f in allowed:
   while p.total_degree()>=f.total_degree()and not p%f:p=p//f
  return not p.total_degree()
 sup=[{k for k,R in enumerate(U['numerators'])if R}for U in r['rows']];hard=[{k for k in X if units(imp(U['numerators'][k]))}for X,U in zip(sup,r['rows'],strict=True)]
 menu=[(i,j)for i,j in combinations(range(n),2)if hard[i]<=sup[j]and hard[j]<=sup[i]];print('unit-coordinate-scout',len(menu),time.perf_counter()-t,flush=True)
 for k,Fs,Vs in [(0,A,AV),(2,C,CV)]:
  L,S=loci(Fs,Vs,menu);print('collisions',k,S,'nonempty',len(L),time.perf_counter()-t,flush=True)
  for ij,K in L.items():
   a0,b0=ij
   for z,x,N in dedup(K):
    X=x.entries()
    # Test the entire affine locus against the 11 solve-pole factors with all complementary controls free.
    j0=0 if k==0 else 9;n0=len(X);G=D.gens();E=list(G);rng=random.Random(476)
    for i in range(n0):E[i+j0]=D.constant(X[i])+sum((N[i,j]*G[j0+j]for j in range(N.ncols())if N[i,j]),D.constant(0))
    def evalpoly(U):
     H=D.constant(0)
     for e,w in U.to_dict().items():
      z=D.constant(w)
      for j,d in enumerate(e):
       if d:z*=E[j]**d
      H+=z
     return H
    FF=[evalpoly(f)for f in F];poles=[i for i,f in enumerate(FF)if not f]
    rec=dict(axis=k,pair=ij,ratio=str(z),affine_dimension=N.ncols(),poles=poles)
    if not poles:
     U=[imp(R)for R in r['rows'][a0]['numerators']];W=[imp(R)for R in r['rows'][b0]['numerators']]
     unit=None;total=0
     for i,j in combinations(range(len(U)),2):
      f=U[i]*W[j]-U[j]*W[i]
      if not f:continue
      f=evalpoly(f);total+=bool(f)
      if f and units(f,FF):
       unit=[i,j];break
     rec.update(unit_minor=unit,nonzero_seen=total)
     if not unit:
      # Each test rematerializes the exact full tensor, dropping any actual proportional packet.
      for Qx in list(trial(x,N,rng,14))[-10:]:
       Vx=[Q(rng.randrange(-5,6),rng.randrange(1,5))for _ in range(3 if k==0 else 9)]
       ax,cx=(Qx,Vx)if k==0 else (Vx,Qx);Z=[*ax,*cx]
       if not all(f(*Z)for f in F):continue
       A1=chart(A,AV,ax);C1=chart(C,CV,cx);U=matdyad(A1,C1);I=ys(U.transpose())
       assert len(I)==n
       B1=rows(U,I).inv()*rows(Q0,I);assert U*B1==Q0
       Bp,Bq=B1.tolist()[a0],B1.tolist()[b0]
       w=next(j for j,v in enumerate(Bp)if v)
       if Bq[w] and all(x*Bq[w]==y*Bp[w]for x,y in zip(Bp,Bq,strict=True)):
        R0=[[u,v,w]for u,v,w in zip(A1,B1.tolist(),C1,strict=True)]
        R1=min((regroup(R0,pi,True)for pi in ((0,1,2),(2,0,1),(2,1,0),(1,0,2))),key=len);assert len(R1)<n
        fname=f'2x6x8_m{len(R1)}_Q_F476-B-pair-collision-{k}-{a0}-{b0}.txt.gz';rec.update(rank=len(R1),file=fname,sha=put_exact(q,R1,fname),parameters=list(map(str,Z)));print('FOUND',rec,flush=True);break
    O.append(rec)
  open('F476-ORLY74-B-PAIR-REGULAR-CHART-SCOUT.json','w').write(json.dumps(dict(source=J['source'],pair_menu=menu,records=O,scope='All factor-unit support obstructions. All finite A/C ratio loci; continuous ratios sampled only. Fixed-ratio entire loci can be excluded by a solve pole; non-excluded B minors may only have finite physical samples.'),separators=(',',':'),default=int)+'\n')
 print('complete',Counter((U['axis'],bool(U['poles']),bool(U.get('unit_minor')),bool(U.get('rank')))for U in O),len(O),time.perf_counter()-t,flush=True)
if __name__=='__main__':run()
