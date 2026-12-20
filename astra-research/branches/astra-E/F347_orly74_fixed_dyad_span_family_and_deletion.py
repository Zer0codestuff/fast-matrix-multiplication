"""Differentiate and search while preserving the full dyad span, rather than a pencil line."""
from collections import Counter
from itertools import product,combinations
from random import Random
from fractions import Fraction
from flint import fmpq,fmpq_mat
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys,null
from F318_double_axis_crop_full_B_border_completion import put_exact
from F175_r45_independent_receiver_atlas import p
import json,time,sys

def readsector(T,fix):
    a0,b0=(fix+1)%3,(fix+2)%3
    A,B,C=[[U[j]for U in T]for j in (a0,b0,fix)];n=len(T);a,b,c=[len(U[0])for U in (A,B,C)]
    N=fmpq_mat([[A[g][i]*C[g][j]for g in range(n)]for i,j in product(range(a),range(c))]);B0=fmpq_mat(B);I=ys(N.transpose());assert len(I)==n
    Pinv=rows(N,I).inv();D=[];rec=[]
    for g,V in enumerate(C):
       M=fmpq_mat(a*c,a)
       for i,w in product(range(a),range(c)):M[i*c+w,i]=V[w]
       E=Pinv*rows(M,I);L=null(M-N*E)
       assert L.ncols()>=1 and any(L.entries())
       D.append(E*L);rec.append(L)
    return (a0,b0,fix),A,B,C,N,B0,D,rec
def run(fn,fix,limit):
   tt=time.perf_counter();q,T=get(fn);order,A,B,C,N,B0,L,D=readsector(T,fix);r=len(T)
   c0=Counter(X.ncols()for X in L);print('fixed dyad space',fix,'dimensions',c0,'normal projected total',sum((n-1)*g for n,g in c0.items()),flush=True)
   K=null(B0.transpose());G=[i for i in range(r)if L[i].ncols()==1];F=[i for i in range(r)if L[i].ncols()>1]
   print('target annihilator dimension',K.ncols(),'rigid slots',len(G),'flexible slots',F,flush=True)
   candidates={};cc=Counter();rng=Random(347)
   def add(v,tag):
      if not any(v):return
      a=next(x for x in v if x);v=tuple(x/a for x in v)
      candidates.setdefault(v,tag)
   def chart(S,cap=0):
      # A normal that vanishes on all static slots except S.
      keep=[i for i in G if i not in S];N0=K*null(rows(K,keep))
      if not N0.ncols():return
      for V in N0.transpose().tolist():add(V,S)
   chart(())
   for t in G:chart((t,))
   for t in combinations(G,2):chart(t)
   for t in combinations(G,3):
      if limit and len(candidates)>=limit:break
      chart(t)
   for V in K.transpose().tolist():add(V,'basis')
   for k in range(limit):
      g=list(range(K.ncols()));rng.shuffle(g)
      v=fmpq_mat([[rng.choice((-1,1))if i in g[:k%5+1]else 0]for i in range(K.ncols())]);add((K*v).entries(),('random',k))
   W0=[]
   for V,tag in candidates.items():
      Z=fmpq_mat([V]);assert not any((Z*B0).entries())
      X=[];info=[]
      for i,E in enumerate(L):
         U=null(Z*E);F0=E*U;D0=D[i]*U
         for j in range(F0.ncols()):X.append([F0[k,j]for k in range(r)]);info.append((i,[D0[k,j]for k in range(D0.nrows())]))
      H=fmpq_mat(X).transpose();J=ys(H);rank=len(J)
      assert rank<r
      H0=cols(H,J);I=ys(H0.transpose());B1=rows(H0,I).inv()*rows(B0,I)
      if H0*B1!=B0:cc['miss target']+=1;continue
      Y=[]
      for w,j in zip(B1.tolist(),J,strict=True):
         i,U=info[j];Z=[None]*3;Z[order[0]]=U;Z[order[1]]=w;Z[order[2]]=C[i];Y.append(Z)
      Y,s=merge(Y);rank=len(Y)
      f=f'2x6x8_m{rank}_Q_F347-dyad-span-hyperplane-fixed{fix}.txt.gz';h0=put_exact(q,Y,f);rec=dict(rank=rank,raw_sha=h0,archive=f,tag=tag,normal=list(map(str,V)));W0.append(rec);print('FOUND',rec,time.perf_counter()-tt,flush=True);break
   R=dict(stock=fn,fixed=fix,group_dimensions=c0,normal_linear_family=sum((n-1)*g for n,g in c0.items()),flexible=F,candidates=len(candidates),records=W0,stats=cc,seconds=time.perf_counter()-tt,
    scope='All fixed-C (or designated fixed mode) rank-one directions inside the identical original dyad span, split into independent affine projective cells. Finite exact search for hyperplanes containing the target across available dyads. New dyads with different fixed factors are not included.')
   (p/f'F347-ORLY74-FIXED-DYAD-SPAN-LEG{fix}.json').write_text(json.dumps(R,indent=2)+'\n');print(R,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
