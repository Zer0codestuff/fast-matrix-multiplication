"""Exact all finite second A/C collision loci and regular combined candidate checks in 14D chart."""
from flint import fmpq as Q,fmpq_poly as P,fmpq_mat as M
from F353_orly74_nonlinear_arc_all_rational_endpoints import det
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F382_orly74_mixed_pole_first_saturation_jets import join,matdyad
from F389_orly74_five_chart_affine_deletion import affine
from F395_orly74_pure_C_collision_finite_part_regroup import regroup
from F318_double_axis_crop_full_B_border_completion import put_exact
from itertools import combinations
from collections import Counter
from random import Random
import gzip,json,time,sys

def loci(F,V,skip=None):
 n=len(F);d=len(V);a=len(F[0]);X=[M([[W[g][i]for W in V]for i in range(a)])for g in range(n)];out={};s=Counter()
 rat=[Q(w)for w in (0,1,-1,2,-2,3,-3,4,-4,5,-5,6,-6,'1/2','-1/2')];names=list(combinations(range(n),2))if skip is None else list(skip)
 for g,h in names:
    U,W=X[g],X[h];aa=M(a,1,F[g]);bb=M(a,1,F[h]);M0=join(U,-aa);N0=join(W,-bb);r0=-1;r1=-1;T0=None;t0=None
    for t in rat[:d+2]:
       v=M0-t*N0;w=U-t*W;r=v.rank();r0=max(r0,w.rank())
       if r>r1:r1=r;T0=v;t0=t
       if (r0,r1)==(d,d+1):break
    if r0<r1:
       ii=ys(T0);jj=ys(cols(T0,ii).transpose());D=det([[P([M0[i,j],-N0[i,j]])for j in ii]for i in jj]);assert D(t0);R=[x for x,e in D.roots()if x];s['finite']+=1
    else:R=[x for x in rat if x];s['continuous']+=1
    for t in R:
        x,K=affine(U-t*W,t*bb-aa)
        if x is None:continue
        out.setdefault((g,h),[]).append((t,x,K));s['consistent']+=1
 return out,s

def trial(x,K,seed,limits):
 yield x.entries()
 if K.ncols():
  intv=[Q(w)for w in (0,1,-1,2,-2,3,-3,'1/2','-1/2','3/2','-3/2')]
  for i in range(K.ncols()):
     for v in (1,-1):yield (x+v*cols(K,[i])).entries()
  for _ in range(limits):yield (x+K*M(K.ncols(),1,[seed.choice(intv)for i in range(K.ncols())])).entries()
def conv(H):return [[list(map(Q,v))for v in U]for U in H]
def chart(F,V,t):return [[w+sum(u*R[g][i]for u,R in zip(t,V,strict=True)if u)for i,w in enumerate(U)]for g,U in enumerate(F)]
def run():
 t0=time.perf_counter();J=json.load(gzip.open('F458-ORLY74-A-LOCKED-EXACT-14-DIMENSIONAL-WITNESS.json.gz','rt'));q,T=get(J['source']);A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=map(len,T[0]);AV,CV=conv(J['A_directions']),conv(J['C_directions']);I=J['pivot_rows'];g,h=J['packet'];goal=matdyad(A,C)*M(B);rng=Random(460)
 AL,SA=loci(A,AV);CL,SC=loci(C,CV,AL.keys());print('exact loci',SA,SC,'A pairs',len(AL),'combined pairs',len(CL),list(CL),time.perf_counter()-t0,flush=True)
 stats=Counter();out=[];records=[];best=n;archives=[]
 SMode=sys.argv[1]if len(sys.argv)>1 else 'matched';pairset=CL if SMode=='matched'else AL
 def dedup(A):
   U={}
   for r,x,N in A:
      H=M([*[v+[0] for v in N.transpose().tolist()],x.entries()+[1]]);X,rr=H.rref();key=tuple(tuple(v)for v in X.tolist()[:rr]);U.setdefault(key,(r,x,N))
   return list(U.values())
 for (g0,h0) in pairset:
  V=dedup(AL[(g0,h0)])
  if (g0,h0)==(g,h):continue
  for r,x,N in V:
   Z=dedup(CL[(g0,h0)]) if SMode=='matched' else [(Q(0),M(len(CV),1),M(len(CV),0))]
   regular=False
   for s,y,L in Z:
    for t in list(trial(x,N,rng,10))[:(16 if SMode=='matched' else 4)]:
     A0=chart(A,AV,t)
     if not all(any(u)for u in A0):stats['A zero factor']+=1
     for z in list(trial(y,L,rng,4))[:4]:
      C0=chart(C,CV,z)
      if not all(any(u)for u in C0):stats['C zero factor']+=1
      F=matdyad(A0,C0);U=rows(F,I)
      if not U.det():
       stats['fixed pivot singular']+=1
       G=ys(F);P0=cols(F,G);K0=ys(P0.transpose());B0=rows(P0,K0).inv()*rows(goal,K0)
       if P0*B0!=goal:
          stats['certified incompatible target']+=1
          continue
       P0=[[A0[t0],v,C0[t0]]for t0,v in zip(G,B0.tolist(),strict=True)]
      else:
       B0=U.inv()*rows(goal,I);assert F*B0==goal
       P0=[[u,v,w]for u,v,w in zip(A0,B0.tolist(),C0,strict=True)]
      P1=regroup(P0,(0,1,2))
      rec=dict(A_pair=[g0,h0],A_ratio=str(r),C_ratio_candidate=str(s),A=list(map(str,t)),C=list(map(str,z)),rank_bound=len(P1),free_A=N.ncols(),free_C=L.ncols());records.append(rec);regular=True
      if len(archives)<12 or len(P1)<best:
       f=f'2x6x8_m{len(P1)}_Q_F460-A-locked-more-collisions-{len(archives)}.txt.gz';sh=put_exact(q,P1,f);rec.update(file=f,sha=sh);archives.append(rec);best=min(best,len(P1));print('verified regular',rec,time.perf_counter()-t0,flush=True)
      break
     if regular:break
    if regular:break
   if not regular:stats['sampled A loci only singular']+=1
  
 out=dict(source=J['source'],A_counts=SA,C_counts=SC,matched_pairs=[list(P)for P in CL],regular_loci=records,archives=archives,stats=stats,best=best,scope='All finite rational proportionality ratios from exact affine pencils (continuous ratios sampled only). Regularity near singular loci sampled, no completeness for that part.')
 print(out,flush=True);open(f'F460-ORLY74-A-LOCKED-EXTRA-COINCIDENCES-{SMode}.json','w').write(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':run()
