"""Exact dual-ray physical crop, hidden harmless completion, and merging for stock (2,6,8)."""
from itertools import product,combinations,permutations
from collections import defaultdict,Counter
from fractions import Fraction
from random import Random
from flint import fmpq,fmpq_mat
from F135_materialize_r45_fixture_leaves import public
from F86_compile_five_stock_sources import exported
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys,null
from compose_E20_exact_rectangular import pack,permute
from F176_full_tensor_nine_columns_cross_group import unpack
from F68_block_channel_transfer_scout import check_q
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT
import json,time,sys

TARGET=(2,6,8)
def subspace(V):
    if not any(w for r in V for w in r):return ()
    S,r=fmpq_mat(V).rref();return tuple(tuple(S[i,j]for j in range(S.ncols()))for i in range(r))
def contains(U,V):
    return not any(V)or len(U)>0 and subspace(list(U)+list(V))==U
def canonical(Q):
    w=next((x for x in Q if x),None)
    return (tuple(q/w for q in Q),w)if w else (None,None)
def merge(L):
    L=[U for U in L if all(any(X)for X in U)];k=len(L)
    while True:
       before=len(L)
       for j in range(3):
          G={};a,b=[i for i in range(3)if i!=j]
          for U in L:
             x,u=canonical(U[a]);y,v=canonical(U[b]);z=tuple(w*u*v for w in U[j])
             if (x,y)in G:G[x,y]=tuple(u+v for u,v in zip(G[x,y],z,strict=True))
             else:G[x,y]=z
          L=[]
          for (x,y),z in G.items():
             if not any(z):continue
             V=[None]*3;V[j],V[a],V[b]=z,x,y;L.append(V)
       if before==len(L):return L,k

def pull(X,q,ax,cut,U,V):
   a=U; b=V;k=q[ax];r=(ax-1)%3;next=(ax+1)%3;d0=k-cut
   K=fmpq_mat(a);L=fmpq_mat(b).transpose();assert(K*L).det()
   N=null(K);G=fmpq_mat([[N[i,j]for j in range(N.ncols())]+[L[i,j]for j in range(cut)]for i in range(k)])
   assert G.det();Gi=G.inv();Q=[v-cut if j==ax else v for j,v in enumerate(q)]
   W=[];hide={r:[],ax:[]}
   for T in X:
      u=T[r]*G;v=Gi*T[ax];Y=[M.entries()for M in T]
      Y[r]=[u[i,j]for i,j in product(range(q[r]),range(d0))]
      Y[ax]=[v[i,j]for i,j in product(range(d0),range(q[next]))]
      hide[r].append([u[i,j]for i,j in product(range(q[r]),range(d0,k))])
      hide[ax].append([v[i,j]for i,j in product(range(d0,k),range(q[next]))])
      W.append(Y)
   return tuple(Q),W,hide,G
def offer(W,line,ax,trials,seed):
    rng=Random(seed);T=[];D=len(line[0]);N=len(W[0][ax]);other=[i for i in range(3)if i!=ax]
    live=[i for i,R in enumerate(W)if all(any(R[h])for h in other)];Live=[i for i in live if any(line[i])]
    dead=[i for i in Live if not any(W[i][ax])];elig=[i for i in Live if any(W[i][ax])]
    M=fmpq_mat(line);b=len(ys(M.transpose()))
    if not b or not elig:return []
    A=fmpq_mat([W[i][ax]for i in range(len(W))])
    ret=[];seen=set()
    for attempt in range(trials):
       if attempt==0:cand=dead+elig
       elif attempt==1:cand=elig+dead
       else:
          W0=dead[:]if attempt%3==0 else []
          if W0:
             R=elig[:];rng.shuffle(R);cand=W0+R
          else:cand=Live[:];rng.shuffle(cand)
       S0=rows(M,cand);rows0=[cand[i]for i in ys(S0.transpose())]
       if tuple(sorted(rows0))in seen:continue
       seen.add(tuple(sorted(rows0)));V=rows(M,rows0);I0=ys(V);B0=cols(V,I0)
       D0=-B0.inv()*rows(A,rows0);C0=cols(M,I0)*D0+A
       rank=sum(any(C0[i,j]for j in range(N))for i in live)
       ret.append((rank,(rows0,I0),D0))
    return sorted(ret,key=lambda u:(u[0],u[1]))
def apply(W,line,ax,steps):
    (_,I0),D=steps;M=cols(fmpq_mat(line),I0)*D+fmpq_mat([U[ax]for U in W]);Z=[U[:]for U in W]
    for i,U in enumerate(Z):U[ax]=[M[i,j]for j in range(M.ncols())]
    return Z
def boards(X,q,ax,cut,N=60):
   prev=(ax-1)%3;D=q[ax];R=[subspace(U[prev].tolist())for U in X];C=[subspace(U[ax].transpose().tolist())for U in X]
   parts=[]
   for V in [R,C]:
      R0=list(dict.fromkeys(U for U in V if len(U)==cut));L=list(dict.fromkeys(U for U in V if len(U)==1))
      if cut==2:
         for U,W in combinations(L,2):
            R0.append(subspace(list(U)+list(W)))
      for t in range(D):
         E=tuple(tuple(fmpq(int(i==(t+j)%D))for i in range(D))for j in range(cut));R0.append(subspace(E))
      R0=list(dict.fromkeys(R0));D0=[]
      for A0 in R0:
         a=sum(1<<j for j,B in enumerate(V)if len(B)<=cut and (B==A0 or cut>1 and contains(A0,B)))
         D0.append((a.bit_count(),a,A0))
      D0.sort(key=lambda i:-i[0]);parts.append(D0 if cut==1 else D0[:N])
   x,y=parts;O=[]
   for a,b,U in x:
      A0=fmpq_mat(U)
      for c,d,V in y:
         if (b|d).bit_count()<max(2,cut+1):continue
         L=fmpq_mat(V).transpose()
         if not (A0*L).det():continue
         O.append(((b|d).bit_count(),U,V,b,d))
   return sorted(O,key=lambda z:-z[0])
def source_list(cap):
   root=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'
   R=[];seen=set()
   for f in sorted(root.glob('*/*.json')):
      if not any(f.name.startswith(x)for x in ('2x6x9_','2x6x10_','2x6x11_','2x7x8_','2x8x8_','3x6x8_','2x7x9_')):continue
      try:
         q,V=exported(f);V=list(V)
         if len(V)>110:continue
         sig=str(q)+str(V)
         if sig in seen:continue
         T=unpack(q,V)
         if q not in ((2,6,8),(2,8,6)) and check_q(q,T):R.append((str(f.relative_to(root)),q,V));seen.add(sig)
      except (KeyError,ValueError,TypeError,AssertionError):continue
   if cap:
     for uri in ['r13/2x6x9-r83.json','r13/2x6x10-r92.json','r12/2x6x11-r102.json','r12/2x7x8-r85.json','r12/2x8x8-r96.json','r12/2x7x9-r96.json']:
        try:
          O=public(uri);q,T=get(O['leaf']);H,V=pack(q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(U)if w}for U in R0))for R0 in T]);R.insert(0,(uri,H,V))
        except (OSError,ValueError,StopIteration,AssertionError)as e:print(uri,type(e).__name__,e,flush=True)
   return R

def run(depth,top,restarts,include):
 tt=time.perf_counter();R=source_list(include);out=[];best=74;vbest=1000
 def test(name,q,L,history,once):
    nonlocal best,vbest
    T=unpack(q,L);Q0=TARGET
    if tuple(q)==Q0:return
    opts=[]
    for ax in range(3):
       drop=q[ax]-Q0[ax]
       if not 0<drop<=2:continue
       all0=boards(T,q,ax,drop)
       for k0,U,V,b,c in all0[:top]:
          Q,W,h,G=pull(T,q,ax,drop,U,V)
          proposals=[(W,None)]
          for leg,S in h.items():
             for r,w,D in offer(W,S,leg,restarts,299+ax)[:3]:
                proposals.append((apply(W,S,leg,(w,D)),dict(leg=leg,pivots=w,fill=[[str(x)for x in y]for y in D.tolist()])))
          for W0,f in proposals:
             Z,m=merge(W0);r=len(Z)
             if r>vbest+15 and Q==Q0:continue
             meta=dict(axis=ax,crop=drop,gauge=[[str(w)for w in R]for R in G.tolist()],old_rank=len(L),pure_zeros=k0,active_before_pair_merge=m,rank=r,completion=f)
             if Q!=Q0:
                opts.append((r,Q,Z,meta));continue
             add=dict(source=name,shape=q,steps=history+[meta],rank=r)
             if r<vbest:vbest=r;print('best',r,name,q,history,meta,flush=True)
             if r<best:
                 Q,V=pack(Q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(F)if w}for F in U))for U in Z]);assert len(V)==r and check_q(Q,unpack(Q,V))
                 f=p/f'2x6x8_m{r}_Q_F299-oblique-completed.txt.gz';h0=put(f,Q,r,iter(V));add.update(archive=f.name,raw_sha=h0);best=r;print('PHYSICAL WIN',add,flush=True)
             if r<=74:out.append(add)
       if all0:print('chart',name,q,ax,'possible gauges',len(all0),'best raw deaths',all0[0][0],'best physical',vbest,time.perf_counter()-tt,flush=True)
    if once and opts:
       opts.sort(key=lambda z:z[0]);seen=set()
       for r,Q,Z,meta in opts:
          if len(seen)>=min(top,6):break
          L=pack(Q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(F)if w}for F in U))for U in Z])[1];tag=str(L)
          if tag in seen:continue
          seen.add(tag);test(name,Q,L,history+[meta],False)
 for name,q,L in R:
    for pi in permutations(range(3)):
       Q=tuple(q[i]for i in pi)
       if any(not 0<=a-b<=2 for a,b in zip(Q,TARGET))or not any(a>b for a,b in zip(Q,TARGET))or max(Q[i]-TARGET[i]for i in range(3))>depth:continue
       Q,V=permute((q,L),pi);test(name,Q,V,[],True)
    (p/f'F299-2x6x8-OBLIQUE-HIDDEN-COMPLETION-{depth}-{top}-{restarts}.json').write_text(json.dumps(dict(records=out,best_physical_verified=best,best_constructed_candidate=vbest,seconds=time.perf_counter()-tt,scope='Finite dual-ray/plane catalogue and harmless one-sided completion from nearby exact sources. Positive only with exact physical replay, no rank lower.'),indent=2)+'\n')
if __name__=='__main__':run(*(int(x)for x in sys.argv[1:]))
