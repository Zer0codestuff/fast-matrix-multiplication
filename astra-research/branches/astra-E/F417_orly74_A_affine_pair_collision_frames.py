"""Find regular exact A-ray coincidences on each classified maximal affine carrier."""
from collections import Counter
from itertools import product,combinations
from random import Random
from flint import fmpq,fmpq_poly,fmpq_mat,fmpq_mpoly_ctx
from F258_stock_arithmetic_exact_beam import get
from F353_orly74_nonlinear_arc_all_rational_endpoints import det
from F40_cross_group_rank_substitution import cols,rows,ys
from F389_orly74_five_chart_affine_deletion import affine
from F382_orly74_mixed_pole_first_saturation_jets import join,matdyad
from F299_stock_268_oblique_crop_completion import merge,canonical
from F318_double_axis_crop_full_B_border_completion import put_exact
from F175_r45_independent_receiver_atlas import p
import time,sys,json,gzip
def run(path,acap):
 t0=time.perf_counter();J=json.load(gzip.open(p/path,'rt'));q,T=get(J['source'])
 A,B,C=[[U[j]for U in T]for j in range(3)];n=len(T);a,b,c=[len(U[0])for U in (A,B,C)];G=matdyad(A,C)*fmpq_mat(B)
 W=[[[fmpq(w)for w in V]for V in Q]for Q in J['A_directions']];d=len(W);X=[fmpq_mat([[U[g][i]for U in W]for i in range(a)])for g in range(n)]
 CT=fmpq_mpoly_ctx.get(tuple(f'x{i}'for i in range(d)));Z=CT.constant(0)
 den=CT.from_dict({tuple(k):fmpq(w)for *k,w in J['denominator']});DF=[U.to_dict()for U,e in den.factor()[1]]
 VV=[0,1,-1,2,-2,3,-3,4,-4,5,-5,fmpq(1,2),fmpq(-1,2)]
 rng=Random(417);records=[];stats=Counter();seen=set();arch=[];dest=p/f'F417-ORLY74-A-PAIR-COLLISION-CARRIER{J["A_linear_carrier"]}.json'
 for g,h in combinations(range(n),2):
    U,V=X[g],X[h];aa=fmpq_mat(a,1,A[g]);bb=fmpq_mat(a,1,A[h]);M=join(U,-aa);N=join(V,-bb)
    r0=-1;r1=-1;T0=None;s0=None
    for t in VV[:d+2]:
       Z0=M-t*N;r=Z0.rank();s=(U-t*V).rank()
       r0=max(r0,s)
       if r>r1:r1=r;T0=Z0;s0=t
       if r0==d and r1==d+1:break
    if r0<r1:
       I=ys(T0);assert len(I)==r1==r0+1
       K=ys(cols(T0,I).transpose());D=det([[fmpq_poly([M[u,v],-N[u,v]])for v in I]for u in K])
       assert D and D(s0);R=[x for x,e in D.roots()if x]
       stats['finite ratio pencil']+=1
    else:
       R=[x for x in VV if x]
       stats['generic continuous compatible pencil']+=1
    for t in R:
       x0,N0=affine(U-t*V,t*bb-aa)
       if x0 is None:continue
       k=N0.ncols();C0=[CT.constant(x0[i,0])+sum((N0[i,j]*CT.gen(j)for j in range(k)if N0[i,j]),Z)for i in range(d)]
       Df=[]
       for H in DF:
          f=Z
          for exp,w in H.items():
              u=CT.constant(w)
              for i,e in enumerate(exp):
                  if e:u*=C0[i]**e
              f+=u
          Df.append(f)
       if not all(Df):
          stats['compatible affine locus entirely in poles']+=1;continue
       stats['regular affine compatible loci']+=1
       points=[(fmpq(0),)*k]+[tuple(rng.choice(VV)for _ in range(k))for _ in range(12)]
       for p0 in points:
          p0=p0+(fmpq(0),)*(d-k)
          if not all(F(*p0)for F in Df):continue
          z=tuple(U(*p0)for U in C0)
          if z in seen:continue
          seen.add(z)
          A1=[[A[u][j]+sum(v*Q[u][j]for v,Q in zip(z,W,strict=True)if v)for j in range(a)]for u in range(n)]
          assert canonical(A1[g])[0]==canonical(A1[h])[0]
          B0=matdyad(A1,C);I0=ys(B0);U=cols(B0,I0);K0=ys(U.transpose());Y=rows(U,K0).inv()*rows(G,K0)
          if U*Y!=G:stats['verified incompatible target']+=1;continue
          Q=[[A1[u],v,C[u]]for u,v in zip(I0,Y.tolist(),strict=True)];Q,_=merge(Q)
          rec=dict(pair=[g,h],ratio=str(t),free=k,parameters=list(map(str,z)),rank_bound=len(Q))
          if len(arch)<acap or len(Q)<74:
             name=f'2x6x8_m{len(Q)}_Q_F417-A-collision-{J["A_linear_carrier"]}-{len(arch)}.txt.gz';sh=put_exact(q,Q,name)
             rec.update(archive=name,sha=sh);arch.append(rec)
             if len(arch)==1 or len(Q)<74:print('FOUND',rec,time.perf_counter()-t0,flush=True)
          records.append(rec);break
 out=dict(source=path,counts=stats,records=records,archives=arch,seconds=time.perf_counter()-t0,scope='Every finite rational ratio over the fixed affine A carrier is tested for exact solvability and pole containment; continuous ratio pencils are sampled. A ray collision is rank preserving unless other factors merge.')
 dest.write_text(json.dumps(out,separators=(',',':'))+'\n')
 print('complete',stats,'records',len(records),'archives',len(arch),time.perf_counter()-t0,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
