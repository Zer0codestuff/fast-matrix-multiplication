"""Add rank-one-difference rays (and exact intersections of defective pencils) to stock crops."""
from collections import Counter,defaultdict
from itertools import product,combinations
from fractions import Fraction
from random import Random
from flint import fmpq,fmpq_poly,fmpq_mat
from F299_stock_268_oblique_crop_completion import pull,canonical,subspace,merge
from F304_stock_cropped_grouped_channels_before_fill import grouped,rob
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys,null
from F176_full_tensor_nine_columns_cross_group import unpack
from compose_E20_exact_rectangular import pack
from F318_double_axis_crop_full_B_border_completion import put_exact
from F175_r45_independent_receiver_atlas import p
import json,time,sys

def arrangement(T):
    n=T[0].ncols();m=T[0].nrows();F={};rays=set();lines=set();C=Counter()
    for i,A in enumerate(T):
       if A.rank()==1:rays.add(subspace(A.tolist())[0])
    for i,j in combinations(range(len(T)),2):
       A,B=T[i],T[j]
       if fmpq_mat([A.entries(),B.entries()]).rank()==1:continue
       E=[[fmpq_poly([A[k,l],-B[k,l]])for l in range(n)]for k in range(m)];g=fmpq_poly()
       for a,b in combinations(range(m),2):
          for c,d in combinations(range(n),2):
             u=E[a][c]*E[b][d]-E[a][d]*E[b][c]
             if u:g=g.gcd(u)if g else u
             if g and g.degree()==0:break
          if g and g.degree()==0:break
       if g:
          for z,x in g.roots():
             if not z:continue
             M=A-z*B
             if M.rank()!=1:continue
             R=subspace(M.tolist())[0];rays.add(R);C['isolated rational roots']+=1
       else:
          W=subspace(A.tolist()+B.tolist())
          assert len(W)in (1,2)
          if len(W)==1:rays.add(W[0])
          else:lines.add(W)
          C['identically rank-one pencils']+=1
    for A,B in combinations(lines,2):
       M=fmpq_mat([*A,*B]).transpose();N=null(M)
       if N.ncols()!=1:continue
       v=[N[i,0]for i in range(2)];rays.add(canonical(tuple(sum(w*x for w,x in zip(v,Y,strict=True))for Y in zip(*A,strict=True)))[0])
    for R,S in lines:
       for j in (1,2,-1):
          r=canonical(tuple(u+j*v for u,v in zip(R,S,strict=True)))[0];rays.add(r)
    for i in range(n):rays.add(tuple(fmpq(j==i)for j in range(n)))
    return sorted(rays),lines,C

def run(name,limit,cap):
  t0=time.perf_counter();q,T=get(name);q,U=pack(q,[(Fraction(1),tuple({j:Fraction(str(w))for j,w in enumerate(V)if w}for V in W))for W in T]);X=unpack(q,U)
  Q=(2,6,8);Diff=[a-b for a,b in zip(q,Q,strict=True)];assert sum(Diff)==1 and max(Diff)==1;ax=Diff.index(1);prev=(ax-1)%3;other=3-ax-prev;tag=f'{q[0]}x{q[1]}x{q[2]}'
  a,al,CA=arrangement([t[prev]for t in X]);b,bl,CB=arrangement([t[ax].transpose()for t in X]);print('pencil arrangements',len(a),len(al),CA,len(b),len(bl),CB,time.perf_counter()-t0,flush=True)
  W0=[];Q=(2,6,8);rng=Random(329);rbest=1000;R=[]
  S=[[subspace(U[prev].tolist()),subspace(U[ax].transpose().tolist())]for U in X]
  score=lambda row,k:sum(len(V[k])==1 and V[k][0]==row for V in S)
  b0=sorted(b,key=lambda r:-score(r,1));a0=sorted(a,key=lambda r:-score(r,0))
  for g,P,Z in [(0,a0,b0),(1,b0,a0)]:
     for t in P:
       w=next(u for u in Z if sum(x*y for x,y in zip(t,u,strict=True)))
       A,B=(t,w)if g==0 else(w,t)
       _,W,H,E=pull(X,q,ax,1,[A],[B]);leg=[ax,prev][g]
       for j in [[prev,ax][g],other]:
          L,V=grouped(W,H[leg],leg,j);d=fmpq_mat(V).rank();pure=len(merge(W)[0])
          W0.append((len(L)-d,pure,len(L),g,j,A,B,L,V,E))
  W0.sort(key=lambda t:(t[0],t[1],t[2],t[3],t[4]));print('best screen',[(a,b,c,g,j)for a,b,c,g,j,*etc in W0[:30]],time.perf_counter()-t0,flush=True)
  tested=0;stats=Counter()
  for lo,pure,n0,g,j,A,B,L,V,E in W0[:limit]:
      leg=[ax,prev][g];out,k=rob(L,V,leg,rng,cap);tested+=1;stats['certified solves']+=k
      if not out:continue
      rank,W,J,K,F,r=out[0]
      if rank>rbest:continue
      rec=dict(rank=rank,grouped_slots=n0,hidden_rank=n0-lo,axis=ax,fill_leg=leg,group_leg=j,pure=pure,crop_rays=[[str(w)for w in A],[str(w)for w in B]],
         gauge=[[str(w)for w in U]for U in E.tolist()],pivots=[list(J),list(K)],completion=[[str(w)for w in U]for U in F.tolist()])
      print('best',rank,'pure',pure,'group',n0,'h_rank',n0-lo,'leg',leg,j,'tested',tested,time.perf_counter()-t0,flush=True)
      if rank<rbest:
         file=f'2x6x8_m{rank}_Q_F329-projective-pencil-crop-from-{tag}.txt.gz';rec.update(file=file,sha=put_exact(Q,W,file));rbest=rank
      R.append(rec)
      (p/f'F329-{tag}-PROJECTIVE-PAIR-PENCIL-CROPS-{limit}-{cap}.json').write_text(json.dumps(dict(source=name,best=rbest,stats=stats,tested=tested,records=R,arrangements=[(len(a),len(al),CA),(len(b),len(bl),CB)],seconds=time.perf_counter()-t0,scope='Every finite pair rank-one pencil parameter found rationally by gcd of all 2x2 minors; both sets of spatial lines intersected, and three rational generic samples per line. For each fixed alpha (if filling B) or beta (if filling A) the complement choice differs by a harmless free fill on that leg. Finite imputed fills; no general rank lower bound.'),indent=2)+'\n')
  print('complete',tested,rbest,stats,time.perf_counter()-t0,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
