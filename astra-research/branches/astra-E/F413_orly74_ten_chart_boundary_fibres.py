"""Finite two-control + exhaustive third-control rational fibres on primitive A chart poles."""
from itertools import product
from collections import Counter
from fractions import Fraction
from random import Random
from flint import fmpq,fmpq_poly,fmpq_mat,fmpq_mpoly_ctx
from F355_orly74_bivariate_boundary_rational_endpoints import sub,params
from F353_orly74_nonlinear_arc_all_rational_endpoints import primitive
from F40_cross_group_rank_substitution import cols,rows,ys
from F299_stock_268_oblique_crop_completion import merge,canonical
from F318_double_axis_crop_full_B_border_completion import put_exact
from F258_stock_arithmetic_exact_beam import get
from F382_orly74_mixed_pole_first_saturation_jets import join,matdyad
from F388_small_dim_polynomial_dyad_rank import small
from F175_r45_independent_receiver_atlas import p
import time,sys,json
def run(path,depth):
  tt=time.perf_counter()
  import gzip
  J=json.load(gzip.open(p/path,'rt'))
  K=json.loads((p/'F341-ORLY74-C-FIXED-EXACT-RATIONAL-PENCILS-menu1.json').read_text())
  q,T=get(J['source']);n=len(T);a,b,c=[len(U)for U in T[0]];A0,B0,C0=[[U[i]for U in T]for i in range(3)]
  W=matdyad(A0,C0)*fmpq_mat(B0);L=sum(J['C_shift_slots'],[]);S=J['C_shift_slots']
  LG={g:i for i,V in enumerate(S)for g in V};fb=[g for g in range(n)if g not in LG]
  dirs=[[[fmpq(w)for w in V]for V in basis]for basis in J['A_directions']]
  d=len(dirs);F=fmpq_mpoly_ctx.get(tuple(f'x{i}'for i in range(d)))
  den=F.from_dict({tuple(k):fmpq(v)for *k,v in J['denominator']})
  Z=[[fmpq(0)]*c for g in L]
  for V,P in zip(Z,J['C_shift_entries'],strict=True):
     for i,w in P:V[i]=fmpq(w)
  stats=Counter();out=[];seen=set();found=[];zero=fmpq_poly()
  sout=[fmpq(x)for x in [0,-1,1,-2,2]][:depth]
  inner=[fmpq(x)for x in [0,-1,1]]
  rng=Random(413);menu=[fmpq(x)for x in [0,-1,1,-2,2,fmpq(1,2),fmpq(-1,2),fmpq(1,3),fmpq(-1,3)]]
  for f,e in den.factor()[1]:
    ff=f.to_dict();j0=next((k for k in range(d)if max(g[k]for g in ff)==1),None)
    if j0 is None:continue
    others=[k for k in range(d)if k!=j0]
    A_pts=[(fmpq(0),)*len(others)]+[tuple(x if i==j else fmpq(0) for i in range(len(others)))for j,x in product(range(len(others)),[-2,-1,1,2])]
    A_pts+=[tuple(rng.choice(menu)for j in others)for _ in range(depth)]
    for v in A_pts:
       z=[fmpq(0)]*d
       for k,w in zip(others,v,strict=True):z[k]=w
       b=f(*z);z[j0]=1;a0=f(*z)-b
       if not a0:
          if not b:
             z[j0]=0
          else:
             continue
       else:z[j0]=-b/a0
       assert not f(*z)
       s=tuple(map(str,z))
       A=[[A0[g][i]+sum(w*U[g][i]for w,U in zip(z,dirs,strict=True))for i in range(a)]for g in range(n)]
       key=tuple(canonical(U)[0]for U in A)
       if key in seen:continue
       seen.add(key);assert all(u is not None for u in key)
       A=[list(u)for u in key]
       P0=matdyad([A[g]for g in fb],[C0[g]for g in fb]);I=ys(P0);Q=cols(P0,I);J0=ys(Q.transpose())
       D0=rows(Q,J0).inv();J1=sorted(set(range(a*c))-set(J0));TT=rows(Q,J1)*D0
       rho=len(I);Y=rows(W,J1)-TT*rows(W,J0)
       rY=Y.rank()
       if rY>min(len(L),73-rho):stats['fixed unaffected target quotient too large']+=1;continue
       def proj(U):return rows(U,J1)-TT*rows(U,J0)
       M=proj(matdyad([A[g]for g in L],[C0[g]for g in L]));N=proj(matdyad([A[g]for g in L],Z))
       # Any row left annihilating the combined base and shift columns also
       # annihilates all z; reject structural impossibility once.
       X=join(M,N);R=cols(X,ys(X));ii=ys(R.transpose())
       if R*rows(R,ii).inv()*rows(Y,ii)!=Y:stats['outside all C-controlled dyad directions']+=1;continue
       stats['viable base A endpoint']+=1
       for k in range(3):
         kk=[u for u in range(3)if u!=k]
         for z1,z2 in product(inner,repeat=2):
           z0=[fmpq(0)]*3;z0[kk[0]]=z1;z0[kk[1]]=z2
           Q=[[fmpq_poly([M[u,j],N[u,j]])if LG[g]==k else fmpq_poly([M[u,j]+z0[LG[g]]*N[u,j]])for j,g in enumerate(L)]for u in range(M.nrows())]
           const,r,D1,D2,s0,n0=small(Q,Y);stats['exact rational z lines']+=1
           roots={u for u,e in D1.roots()}
           if D2 is not None:
             if D2.degree()<=0:stats['generic target obstruction constant']+=1;continue
             roots.update(u for u,e in D2.roots())
           elif rho+const+r<74:roots.add(fmpq(s0))
           # At regular augmented-compatible rank74 a zero input factor can
           # still matter, but this pass only seeks dyad rank drop.
           for t in sorted(roots):
             z0[k]=t;PP=fmpq_mat([[w(t)for w in V]for V in Q]);X=ys(PP)
             if rho+len(X)>73:continue
             S0=cols(PP,X);J0=ys(S0.transpose());V0=rows(S0,J0).inv()*rows(Y,J0)
             if S0*V0!=Y:
                stats['rank≤73 but target incompatible']+=1;continue
             C1=[U[:]for U in C0]
             for g,v in zip(L,Z,strict=True):C1[g]=[x+z0[LG[g]]*y for x,y in zip(C1[g],v,strict=True)]
             M0=matdyad(A,C1);G=ys(M0);M1=cols(M0,G);I1=ys(M1.transpose());B=rows(M1,I1).inv()*rows(W,I1);assert M1*B==W
             PP=[[A[g],v,C1[g]]for g,v in zip(G,B.tolist(),strict=True)];P1,_=merge(PP)
             assert len(P1)<=73
             name=f'2x6x8_m{len(P1)}_Q_F413-three-C-controls-A-pole-{len(found)}.txt.gz';sha=put_exact(q,P1,name)
             rec=dict(pole=str(f),parameter=str(s),controls=list(map(str,z0)),rank_bound=len(P1),archive=name,sha=sha)
             found.append(rec);print('FOUND',rec,time.perf_counter()-tt,flush=True)
             dest=p/f'F413-ORLY74-TEN-CHART-A-POLE-C-FIBRES-depth{depth}-carrier{J["A_linear_carrier"]}.json'
             dest.write_text(json.dumps(dict(source=path,counts=stats,found=found,seconds=time.perf_counter()-tt),separators=(',',':'))+'\n')
       out.append([str(f),str(s),rho,rY])
       print('finished',str(f),str(s),'unaffected rank',rho,'target quotient rank',rY,'time',time.perf_counter()-tt,'stats',stats,flush=True)
    (p/f'F413-ORLY74-TEN-CHART-A-POLE-C-FIBRES-depth{depth}-carrier{J["A_linear_carrier"]}.json').write_text(json.dumps(dict(source=path,counts=stats,found=found,viable_A_points=out,seconds=time.perf_counter()-tt,
      scope='Finite rational A points on known primitive pole components, finite 2-control grid and exact all roots of pinned determinant with the third C control. Searches compatible dyad rank <74, not all decompositions or all parameter tuples.'),separators=(',',':'))+'\n')
  print('complete',stats,found,time.perf_counter()-tt,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
