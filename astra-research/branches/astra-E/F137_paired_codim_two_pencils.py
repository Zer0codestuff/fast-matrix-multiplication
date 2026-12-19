"""Codim-two paired restrictions: exact rank-one obstacles from coefficient Grassmann pencils."""
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
import json,time,sys
from flint import fmpq_mat
from sympy import symbols,groebner,Rational,expand,Poly,solve_poly_system
from F123_r45_exact_singleton_atlas import spaces
from F40_cross_group_rank_substitution import cols,rows,sha,null
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
from F124_modular_pencil_price_floor import rowbasis,linear
p=Path(__file__).parent

def det2(a,b,c,d):return expand(a*d-b*c)
def det3(A,i,j):
 u,v,w=i;a,b,c=j
 return expand(A[u][a]*(A[v][b]*A[w][c]-A[v][c]*A[w][b])-A[u][b]*(A[v][a]*A[w][c]-A[v][c]*A[w][a])+A[u][c]*(A[v][a]*A[w][b]-A[v][b]*A[w][a]))
def canon(A):
 R,r=A.rref();return sha(rows(R,list(range(r))))
@lru_cache(None)
def list_k(L,W):
 M=[C(A)for A in L];r=len(M);d=M[0].ncols();s=M[0].nrows();W=C(W);assert W.nrows()==d and W.ncols()==2
 if r<=2:return dict(arbitrary=True,choices=[],charts=[dict(conservative='effective rank <=2, kernel line not explored')])
 assert r==3
 V=[[[Rational(str(x))for x in row]for row in m.tolist()]for m in M];w=[[Rational(str(x))for x in row]for row in W.tolist()];allQ=set();charts=[];arb=False
 for j in range(3):
    root=[i for i in range(3)if i!=j];X=symbols('x y');Z=[[V[k][i][l]-a*V[j][i][l]for l in range(d)]for k,a in zip(root,X,strict=True)for i in range(s)]
    Z=[z for z in Z if any(z)];B=[tuple(expand(sum(a*b for a,b in zip(z,t,strict=True)))for t in zip(*w,strict=True))for z in Z]
    I={det3(Z,u,v)for u in combinations(range(len(Z)),3)for v in combinations(range(d),3)}-{0};I=sorted(I,key=str)
    P={det2(*B[u],*B[v])for u,v in combinations(range(len(Z)),2)}-{0};P=sorted(P,key=str)
    g=groebner(I,*X,domain='QQ');G=[str(v.as_expr()) for v in g.polys]
    if G==['1']:charts.append(dict(patch=j,ideal=G,rank2_pairing_minors=[],outcome='empty'));continue
    # Rank-one carriers can extend to a 2-plane. A compatible such ray must have
    # nonzero projection to W. Check and conservatively leave any such family open.
    I1={det2(Z[u][a],Z[u][b],Z[v][a],Z[v][b])for u,v in combinations(range(len(Z)),2)for a,b in combinations(range(d),2)}-{0}
    g1=groebner(sorted(I1,key=str),*X,domain='QQ');G1=[str(v.as_expr()) for v in g1.polys];v1={g1.reduce(t)[1]for h in B for t in h}-{0};rankone_unknown=[]
    if G1!=['1'] and v1:
       zz=symbols('t')
       for v in sorted(v1,key=str):
          h=groebner([*[w0.as_expr()for w0 in g1.polys],1-zz*v],*X,zz,domain='QQ')
          if [str(t.as_expr())for t in h.polys]!=['1']:rankone_unknown.append(str(v))
    if rankone_unknown:
       arb=True;charts.append(dict(patch=j,rank1_ideal=G1,outcome='compatible rank-one carriers left unrestricted',unknown=rankone_unknown))
    V0={g.reduce(P0)[1]for P0 in P}-{0}
    if not V0:charts.append(dict(patch=j,ideal=G,rank2_pairing_minors=[],outcome='always singular'));continue
    PP=[str(v)for v in sorted(V0,key=str)]
    if not g.is_zero_dimensional:
       z=symbols('t');unknown=[]
       for R in V0:
          f=groebner([*[v.as_expr()for v in g.polys],1-z*R],*X,z,domain='QQ')
          if [str(v.as_expr())for v in f.polys]!=['1']:unknown.append(str(R))
       if unknown:
          arb=True;charts.append(dict(patch=j,ideal=G,rank2_pairing_minors=PP,outcome='nonzero family not resolved',unknown=unknown))
       else:charts.append(dict(patch=j,ideal=G,rank2_pairing_minors=PP,outcome='empty saturated patches'))
       continue
    try:opt=solve_poly_system([v.as_expr()for v in g.polys],*X,strict=True)
    except (NotImplementedError,ValueError):opt=None
    if opt is None:arb=True;charts.append(dict(patch=j,ideal=G,rank2_pairing_minors=PP,outcome='solver did not resolve'));continue
    found=[]
    for s0 in opt:
       if any(v.is_Rational is None for v in s0):arb=True;continue
       if not all(v.is_Rational for v in s0):continue
       if not any(t.subs(dict(zip(X,s0,strict=True))) for t in V0):continue
       T=C([[v.subs(dict(zip(X,s0,strict=True))) for v in row]for row in Z]);assert T.rank()==2 and (T*W).rank()==2
       k0=canon(T);allQ.add(k0);found.append([str(v)for v in s0])
    charts.append(dict(patch=j,ideal=G,rank2_pairing_minors=PP,outcome='zero-dimensional complete rational points',points=found))
 return dict(arbitrary=arb,choices=sorted(allQ),charts=charts)

def run(r):
 F=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'];H=[z for z in F if z['source']['ordinary_orientation']==0 and len(z['source']['cut'])==r];assert H;Z=H[0]['source'];q=tuple(Z['shape']);file=Z['source'];DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};A=[tuple(C(V.tolist())for V in W)for W in outer_read(q,DB[file])];assert check_q(q,A);S=[next(x for x in U[0].entries()if x)for U in A];G0=Z.get('group_tags')or Z['groups'];idx=[i for i,G in enumerate(G0)if len(G)==1];T=[G0[i][0]for i in idx];NG=[G for G in G0 if len(G)>1];ig=[i for i,G in enumerate(G0)if len(G)>1];d=q[2];t=time.perf_counter();P=table();L,X,LB=spaces([A[k][1]for k in T],d,d-r);RR,Y,RB=spaces([A[k][2].transpose()for k in T],d,d-r)
 C0=json.loads((p/f'F133c-R45-EXACT-PAIRED-PALETTE-PRICE-FLOOR-r{r}.json').read_text());Prior={(z['left'],z['right']):z for z in C0['profile_floors']};J=[];cuts=[]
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
   Q=[];K=set();base=[]
   for s,(G,P0) in enumerate(zip(LL,NG,strict=True)):
      if len(G)<=1:
         Q.append(dict(group=ig[s],ambient_rank=len(G),arbitrary=True,choices=[],charts=[]));base.append(1);continue
      U=list_k(tuple(map(sha,G)),sha(w));base.append(1 if U['arbitrary']or U.get('line_compatible') else 2);Q.append(dict(group=ig[s],ambient_rank=len(G),**U));K.update(U['choices'])
   # Remaining cells have no cost-threatening rational zero strata; use F133b flag.
   assert not any(c.get('zero_set') and c['floor'][0]<H[0]['old']for c in z['cert'])
   sb=[sum(C0[g][base[k]]for k,g in enumerate(ig))+O for C0,O in zip(cuts,Off,strict=True)]
   rows0=[dict(mask=None,group_ranks_lower=base,prices=sb)]
   for K0 in sorted(K):
      Z0=null(C(K0));RR=[rowbasis(fmpq_mat([(M*Z0).entries()for M in G])).nrows()if G else 0 for G in LL]
      S0=[sum(C0[g][RR[k]]for k,g in enumerate(ig))+O for C0,O in zip(cuts,Off,strict=True)]
      rows0.append(dict(mask=K0,group_ranks_actual=RR,prices=S0))
   cc=[min(H[k]['old'],max(f,min(u['prices'][k]for u in rows0)))for k,f in enumerate(floor)]
   print(i,j,z['prices'],'->',cc,'known exact crop2 choices',len(K),'base',base,flush=True)
   J.append(dict(left=i,right=j,ambient_dims=z['ambient_dims'],prices=cc,prior=z['prices'],null_pairing_vector=sha(w),closed_rankone_chart_certificates=Q,exact_rankone_options=rows0))
 out=dict(r=r,source=file,outer_exact=(q[0]*q[1]*q[2])**2,exact_ambient_pair_count=len(J),fixtures=[dict(shape=z['actual_shape'],after=z['rank'],floor=min(v['prices'][k]for v in J),exact_same_width_only=True,prior_lit=z['old'])for k,z in enumerate(H)],profile_floors=J,seconds=time.perf_counter()-t,scope='Rigorous all-GL_Q fixed-width catalogue price lower. Remaining fixed-side codim-two cells split by coefficient planes of each triple rank<=1. Rank two annihilator carriers must pair nondegenerately with kernel w. Enumerate patches of coefficient 2-planes, exact Groebner ideal of all 3×3 stack minors, and saturated pairing minors. Finite rational point sets explicitly yield carrier options; unsolved families conservatively left unrestricted. Exact rational zero strata pre-bounded. No global rank lower.')
 (p/f'F137-R45-PAIRED-CODIM-TWO-PRICE-FLOOR-r{r}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v if k!='profile_floors'else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
