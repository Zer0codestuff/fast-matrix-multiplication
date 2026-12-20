"""Exact best one-dimensional hidden-row changes, via affine intersections of grouped rank-drop loci."""
from collections import defaultdict,Counter
from itertools import product,combinations,permutations
from fractions import Fraction
from pathlib import Path
from flint import fmpq,fmpq_mat
from F299_stock_268_oblique_crop_completion import pull,canonical,merge,apply
from F304_stock_cropped_grouped_channels_before_fill import grouped
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys,null,rankfactor,try_column
from F176_full_tensor_nine_columns_cross_group import unpack
from compose_E20_exact_rectangular import pack,permute
from F68_block_channel_transfer_scout import check_q
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
import json,time,sys,hashlib
def add(a,b):return tuple(x+y for x,y in zip(a,b,strict=True))
def sub(a,b):return tuple(x-y for x,y in zip(a,b,strict=True))
def mul(s,a):return tuple(s*x for x in a)
def span(U,n):
 if not U:return ()
 X,q=fmpq_mat(U).rref();return tuple(tuple(X[i,j]for j in range(n))for i in range(q))
def rem(x,U):
 V=list(x)
 for X in U:
   i=next(i for i,w in enumerate(X)if w);a=V[i]/X[i]
   if a:V=[w-a*b for w,b in zip(V,X,strict=True)]
 return tuple(V)
def canon(x,U,n):
 V=span(U,n);return rem(x,V),V
def cap(X,Y,n):
 a,U=X;b,V=Y
 if not U:return X if not any(rem(sub(a,b),V))else None
 if not V:return Y if not any(rem(sub(b,a),U))else None
 W=fmpq_mat(list(U)+[mul(-1,v)for v in V]).transpose()
 z=try_column(W,fmpq_mat([[w]for w in sub(b,a)]))
 if z is None:return None
 c=dict(z);u=add(a,tuple(sum(c.get(j,0)*X[i]for j,X in enumerate(U))for i in range(n)))
 K=null(W)
 if not K.ncols():return u,()
 M=fmpq_mat(U).transpose()*rows(K,range(len(U)))
 return canon(u,M.transpose().tolist(),n)
def records(f):
 root=json.load(open(f));return sorted(root['records'],key=lambda R:(R['active'],R['hidden_rank'],R['frame'],R['fill_leg']))
def run(f,limit):
 tt=time.perf_counter();best=74;seen=set();R=[];sc=Counter()
 for rec in records(f):
    if rec['active']>74:continue
    sig=hashlib.sha256(json.dumps([rec['source'],rec['gauge'],rec['fill_leg'],rec['group_leg'],rec['pivot_rows'],rec['pivot_columns']]).encode()).hexdigest()
    if sig in seen:continue
    seen.add(sig)
    if len(seen)>limit:break
    oldq,T=get(rec['source']);q,Z=pack(oldq,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(V)if w}for V in U))for U in T]);q,Z=permute((q,Z),tuple(rec['orientation']))
    X=unpack(q,Z);ax=rec['axis'];g=rec['group_leg'];leg=rec['fill_leg'];r=rec['cut'];k=q[ax]
    E=fmpq_mat([[fmpq(w)for w in U]for U in rec['gauge']]);U=rows(E.inv(),range(k-r,k)).tolist();V=cols(E,range(k-r,k)).transpose().tolist()
    q,W,H,E0=pull(X,q,ax,r,[tuple(U0)for U0 in U],[tuple(V0)for V0 in V]);assert q==(2,6,8)and E0==E
    W,h=grouped(W,H[leg],leg,g);D=fmpq_mat([[fmpq(w)for w in U]for U in rec['fill']]);I=rec['pivot_rows'];J=rec['pivot_columns'];old=apply(W,h,leg,((I,J),D))
    assert len(merge(old)[0])==rec['active']
    N=len(W[0][leg]);B=cols(fmpq_mat(h),J);C=defaultdict(list)
    for i,U in enumerate(old):C[tuple(U[g])].append(i)
    for cut in I:
       V=null(rows(B,[i for i in I if i!=cut]));assert V.ncols()==1
       v=[V[i,0]for i in range(V.nrows())]
       z=[(B*V)[i,0]for i in range(len(old))] if False else (B*V).entries()
       F=Counter();r0=0
       for L in C.values():
          h0=next((i for i in L if z[i]),None);W0=[tuple(old[i][leg])for i in L]
          if h0 is None:r0+=len(span(W0,N));continue
          q0=z[h0];a=tuple(old[h0][leg]);S=[sub(old[i][leg],mul(z[i]/q0,a))for i in L if i!=h0]
          B0=span(S,N);r0+=len(B0)+1;X=canon(mul(-1/q0,a),B0,N);F[X]+=1
       if len(F)==0:continue
       Max=r0-best+1
       if Max<=0:Max=1
       # Distinct affine incidences, closure under pairwise intersection; all proper
       # intersections drop dimension, so memoization bounds depth by the rank.
       pool=list(F);full=set(pool);ii=0
       while ii<len(pool):
          X=pool[ii];ii+=1
          if not X[1]:continue
          for Y in F:
             A0=cap(X,Y,N)
             if A0 is not None and A0 not in full:full.add(A0);pool.append(A0)
       sc['incidence nodes']+=len(pool)
       choose=[]
       for x,Y in pool:
          w=sum(n for (z0,A0),n in F.items()if not any(rem(sub(x,z0),A0)))
          if w>=Max:choose.append((w,x))
       for w,x in sorted(choose,reverse=True):
          D0=D+V*fmpq_mat([x]);T0=apply(W,h,leg,((I,J),D0));S0,n0=merge(T0)
          if len(S0)>=best:continue
          for kk in range(3):
             # Rank factor the full common-fixed-factor packet; this also handles
             # 3+ channel dependence not caught by pair merging alone.
             G=defaultdict(list)
             for R0 in S0:
                a0,c0=canonical(R0[kk]);G[a0].append((c0,R0))
             out=[];a,b=[i for i in range(3)if i!=kk];dim=[q[i]*q[(i+1)%3]for i in range(3)]
             for U,Tt in G.items():
                M=fmpq_mat(dim[a],dim[b])
                for c0,R0 in Tt:M+=fmpq_mat([[c0*x*y for y in R0[b]]for x in R0[a]])
                A0,B0=rankfactor(M)
                for j0 in range(A0.ncols()):
                   X=[None]*3;X[kk]=U;X[a]=[A0[i,j0]for i in range(dim[a])];X[b]=B0.tolist()[j0];out.append(X)
             S0=out
          n=len(S0)
          if n>=best:continue
          Q,U=pack(q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(U)if w}for U in W))for W in S0]);assert n==len(U)and check_q(Q,unpack(Q,U))
          fn=p/f'2x6x8_m{n}_Q_F316-affine-ghost-incidence.txt.gz';h0=put(fn,Q,n,iter(U));best=n
          rr=dict(rank=n,source_layout=rec['source'],frame=rec['frame'],original_pivots=I,varied_row=cut,archive=fn.name,raw_sha=h0,raw_linear_fill=[[str(w)for w in R]for R in D0.tolist()])
          R.append(rr);print('FOUND',rr,time.perf_counter()-tt,flush=True)
    if len(seen)%5==0:print('checked layouts',len(seen),'nodes',sc['incidence nodes'],'best',best,time.perf_counter()-tt,flush=True)
    (p/f'F316-268-EXACT-ONE-GHOST-DIRECTION-AFFINE-INCIDENCE-{limit}.json').write_text(json.dumps(dict(records=R,source=f,best=best,checked_layouts=len(seen),nodes=sc['incidence nodes'],seconds=time.perf_counter()-tt,scope='For each saved layout/pivot basis and chosen 1D variation of hidden input, all common-fixed-factor group-rank events are rational affine subspaces. Complete intersection closure for those loci; still only scoped one-direction changes.'),indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]))
