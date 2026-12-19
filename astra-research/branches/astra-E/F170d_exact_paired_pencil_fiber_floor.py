"""Close codimension-one all-GL_Q price cells by exact rank-one pencil saturation."""
from pathlib import Path
from itertools import product,combinations
from math import lcm
import json,time,sys
from flint import fmpq_mat
from sympy import symbols,groebner,Rational,expand,Poly,Matrix
from F123_r45_exact_singleton_atlas import spaces
from F40_cross_group_rank_substitution import cols,rows,sha,null
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
from F124_modular_pencil_price_floor import rowbasis,linear
p=Path(__file__).parent

def test(M,w):
 if not M:return 0,[]
 k=len(M);hw=[V*w for V in M];k0=hw[0].nrows();q=[]
 for i in range(k0):
    a0=[U[i,0]for U in hw];j=next((k for k,t in enumerate(a0)if t),None)
    if j is None:continue
    V=M[j]/a0[j];L=[M[b]-a0[b]*V for b in range(len(M))if b!=j];X=symbols('x:'+str(len(L)))
    N=[[Rational(str(V[u,v]))+sum(Rational(str(B[u,v]))*x for B,x in zip(L,X,strict=True))for v in range(V.ncols())]for u in range(V.nrows())]
    polys={expand(N[i0][j0]*N[i1][j1]-N[i0][j1]*N[i1][j0])for i0,i1 in combinations(range(V.nrows()),2)for j0,j1 in combinations(range(V.ncols()),2)}-{0};pp=sorted(polys,key=str)
    if any(not t.free_symbols for t in polys):empty=True;G=['1 (constant nonzero minor)']
    elif not X:empty=False;G=[]
    else:
       g=groebner(pp,*X,domain='QQ');G=[str(v.as_expr()) for v in g.polys];empty=G==['1']
    fd=len(X)
    if empty:fd=-1
    elif X:
       eq=[v.as_expr()for v in g.polys] if pp else []
       lin=[t for t in eq if Poly(t,*X).total_degree()==1]
       # For a fixed row ray K, normalized row i along that ray is uniquely prescribed
       # by K(w)=1. Hence equations for row_i tangent must also be imposed.
       mat0=[list(t.coeff(x)for x in X)for t in lin]+[list(expand(z).coeff(x)for x in X)for z in N[i]]
       rk=Matrix(mat0).rank() if mat0 else 0
       fd=len(X)-rk
    else:mat0=[];rk=0
    q.append(dict(row_normalized_to_one=i,pivot_parameter=j,minors=list(map(str,pp)),reduced_groebner=G,empty=empty,max_fiber_dimension=fd))
 return max([0]+[1+t['max_fiber_dimension']for t in q]),q

def run(r):
 F=json.loads((p/'F151-EXTENDED-CUMULATIVE-PORTFOLIO-cap96.json').read_text())['results'];H=[z for z in F if z['actual_shape']==[12,84,78] and z['source']['ordinary_orientation']==0 and len(z['source']['cut'])==r];assert H;Z=H[0]['source'];q=tuple(Z['shape']);file=Z['source'];DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};A=[tuple(C(V.tolist())for V in W)for W in outer_read(q,DB[file])];assert check_q(q,A);S=[next(x for x in U[0].entries()if x)for U in A];G0=Z.get('group_tags')or Z['groups'];idx=[i for i,G in enumerate(G0)if len(G)==1];T=[G0[i][0]for i in idx];NG=[G for G in G0 if len(G)>1];ig=[i for i,G in enumerate(G0)if len(G)>1];d=q[2];t=time.perf_counter();P=table();L,X,LB=spaces([A[k][1]for k in T],d,d-r);R,Y,RB=spaces([A[k][2].transpose()for k in T],d,d-r)
 C0=json.loads((p/f'F170c-R45-PAIRED-ZERO-STRATA-PRICE-FLOOR-r{r}.json').read_text());Prior={(z['left'],z['right']):z for z in C0['profile_floors']};J=[];cuts=[]
 for W in H:
   a,b,lo,hi=W['params'];cuts.append([[P[tuple(sorted((a,b,k*lo+m*hi)))]for m in range(k+1)]for k in map(len,G0)])
 for (i,j),z in Prior.items():
   x,y=X[i],Y[j];mask=LB[i]|RB[j];low=z['prior'];floor=z['prices'][:];cert=[]
   if sorted([x.ncols(),y.ncols()])!=[r,r+1] or all(a>b['rank']for a,b in zip(floor,H,strict=True)):
     J.append(dict(left=i,right=j,ambient_dims=z['ambient_dims'],prices=floor,prior=z['prices'],cert=cert));continue
   LL=[];side=x.ncols()==r;crop=1;dim=r+crop;Off=[sum(cuts[k][g][1-((mask>>idx.index(g))&1)]for g in idx)for k in range(len(H))]
   w=null(x.transpose()*y if side else y.transpose()*x)
   assert w.ncols()==1
   for G in NG:
      if side:
         B=[S[k]*(A[k][1]*x) for k in G];T=[A[k][2].transpose()*y for k in G]
      else:
         B=[S[k]*(y.transpose()*A[k][2]) for k in G];T=[A[k][1]*x for k in G]
      R0=rowbasis(fmpq_mat([U.entries()for U in B]).transpose());LL.append(linear(T,R0))
   cc=[10**50]*len(H)
   # Directly certify whether price-lowering triple ranks are impossible after any paired hyperplane choice.
   low1=[];Q=[]
   zL=[z0 for z0 in z['cert'] if not all(x>W['rank']for x,W in zip(z0['floor'],H,strict=True))]
   for s,(G,P0) in enumerate(zip(LL,NG,strict=True)):
      if not G:low1.append(0);Q.append(None);continue
      # Coefficient space must first be quotiented by the ambient kernel.
      E0=rowbasis(fmpq_mat([M.entries()for M in G]));D0=[fmpq_mat([list(l[k:k+dim])for k in range(0,len(l),dim)])for l in E0.tolist()]
      drop,tc=test(D0,w)
      lb=len(D0)-drop
      low1.append(lb);Q.append(dict(group=ig[s],ambient_rank=len(D0),maximum_paired_rank_drop=drop,minimum_rank=lb,chart_checks=tc))
   for z0 in zL:
      sel=z0['zero_set'];glo=[0 if sel>>s&1 else max(1,low1[s])for s in range(len(NG))]
      if any(sel>>s&1 and low1[s]>0 for s in range(len(NG))):continue
      V=[max(z0['floor'][k],sum(cuts[k][j0][glo[s0]]for s0,j0 in enumerate(ig))+Off[k])for k in range(len(H))]
      cc=[min(a,b)for a,b in zip(cc,V,strict=True)]
   for z0 in z['cert']:
      if z0 in zL:continue
      cc=[min(a,b)for a,b in zip(cc,z0['floor'],strict=True)]
   print(i,j,z['prices'],'->',cc,'triple lower',low1,flush=True)
   J.append(dict(left=i,right=j,ambient_dims=z['ambient_dims'],prices=cc,prior=z['prices'],null_pairing_vector=sha(w),closed_rankone_chart_certificates=Q,cert=Q))
 out=dict(r=r,source=file,outer_exact=(q[0]*q[1]*q[2])**2,exact_ambient_pair_count=len(J),fixtures=[dict(shape=z['actual_shape'],after=z['rank'],floor=min(v['prices'][k]for v in J),exact_same_width_only=True,prior_lit=z['old'])for k,z in enumerate(H)],profile_floors=J,seconds=time.perf_counter()-t,scope='Rigorous all-GL_Q fixed-width catalogue price lower. In a one-fixed-side codimension-one live ambient cell, right/left pairing fails iff hyperplane missing covector kills its pairing-kernel vector w. To lower a multi-term channel rank (after quotienting its ambient kernel) some nonzero pencil matrix must have all rows in that covector ray, hence rank1 and Mw nonzero. Normalize each nonzero component of Mw separately; a unit Groebner ideal gives no drop. Otherwise impose linear equations from that ideal together with constant normalized row i. A k-dimensional dropped coefficient subspace has a k-1-dimensional fiber there, yielding the bound; valid over algebraic closure. No global rank lower.')
 (p/f'F170d-R45-EXACT-PAIRED-PALETTE-PRICE-FLOOR-r{r}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v if k!='profile_floors'else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
