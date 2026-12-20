"""Separable Laurent/evaluation recombination of exact six-variable rank-63 group surfaces."""
from itertools import product,combinations
from collections import defaultdict,Counter
from pathlib import Path
from math import comb
import json,time,sys
from flint import fmpq,fmpq_mpoly_ctx,fmpq_mat,nmod_mat
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack,shape_back
from F68_block_channel_transfer_scout import check_q
from F40_cross_group_rank_substitution import cols,rows,sha,ys
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def run(bundle,dim,depth):
  t0=time.perf_counter();J=json.loads(Path(bundle).read_text());q=(3,3,9)
  rec=next(r for r in reversed(J['records'])if len(r['ids'])==dim and r['surfaces']);F=rec['surfaces'][0]
  ctx=fmpq_mpoly_ctx.get(tuple(f'x{i+1}'for i in range(dim)));X=ctx.gens()
  Z0=ctx.from_dict({tuple(k):fmpq(w)for k,w in F['denominator']})
  P=[ctx.from_dict({tuple(k):fmpq(w)for k,w in V})for V in F['numerators']]
  # The displayed family has product(1+s*x_i) over a subset of variables.
  sign=[int(Z0.to_dict().get(tuple(int(i==j)for i in range(dim)),0))for j in range(dim)]
  d=ctx.constant(1)
  for s,x in zip(sign,X,strict=True):d*=1+s*x
  assert d==Z0
  ff=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source'];_,V=exported(ff);T=unpack(q,V)
  n=len(T);A,B,C=9,27,27;off=54
  W=[next(x for x in O[0].entries()if x)for O in T];N=[O[0]/v for O,v in zip(T,W,strict=True)]
  G=defaultdict(list)
  for i,V in enumerate(N):G[tuple(V.entries())].append(i)
  Groups=list(G.values());U=fmpq_mat([[N[x[0]].entries()[j] for x in Groups]for j in range(A)])
  Goal=fmpq_mat(A,B*C)
  for a,b,c in product(*map(range,q)):Goal[a*q[1]+b,(b*q[2]+c)*C+c*q[0]+a]=1
  PM=[];Q=ctx.constant(0)
  for g in Groups:
     H={}
     for t in g:
        for i,j in product(range(B),range(C)):
           a,b=P[t*off+i],P[t*off+B+j]
           if a and b:H[i* C+j]=H.get(i*C+j,Q)+W[t]*a*b
     PM.append(H)
  # Cancel common denominator factors entrywise; a functional acts on the
  # rational function itself, not on an arbitrary numerator representation.
  cache={}
  def prep(poly):
     a=tuple(sorted((tuple(map(int,e)),w)for e,w in poly.to_dict().items()))
     if a in cache:return cache[a]
     v=[]
     for s,x in zip(sign,X,strict=True):
        if not s:v.append(0);continue
        r=2
        while r>0:
           f,g=divmod(poly,1+s*x)
           if g:break
           poly=f;r-=1
        v.append(r)
     L=tuple((tuple(map(int,e)),w)for e,w in poly.to_dict().items());cache[a]=(L,tuple(v));return L,tuple(v)
  V=[{i:prep(w)for i,w in M.items()if w}for M in PM]
  print('groups',len(V),'coordinate polys',len(cache),'nonzero',sum(map(len,V)),'signs',sign,flush=True)
  def weight(i,e,k,t):
     s=sign[i];typ,v,w=t
     if typ=='eval':return fmpq(v)**e/(1+s*fmpq(v))**k
     if typ=='pole':
        assert s
        # y=x-a, denominator=s^k*y^k, a=-1/s. Take constant + a1*y^-1 + a2*y^-2.
        a=-s;v0=fmpq(0)
        for j,c in enumerate((1,v,w)):
           h=k-j
           if 0<=h<=e:v0+=c*comb(e,h)*fmpq(a)**(e-h)
        return v0/(s**k)
     if typ=='infinity':
        # y=1/x, x^e/(1+s*x)^k=y^(k-e)/(y+s)^k.
        val=fmpq(0)
        for j,c in enumerate((1,v,w)):
           h=e-k-j
           if h<0:continue
           if k==0:
              if not h:val+=c
           else:val+=fmpq(c*((-1)**h)*comb(k+h-1,h))/(s**(k+h))
        return val
     raise AssertionError
  prime=65521
  def mod(w):return int(w.numerator)*pow(int(w.denominator),-1,prime)%prime
  fcache={}
  def evalF(i,e,k,t):
     a=i,e,k,t
     if a not in fcache:fcache[a]=weight(*a)
     return fcache[a]
  def scan(tags,exact=False):
     X={};rows=[]
     for F0 in V:
        P0=[fmpq(0)]*(B*C)
        for i,K in F0.items():
          if K not in X:
             Y,S=K;w=fmpq(0)
             for e,v in Y:
                for t,k in enumerate(e):
                   v*=evalF(t,k,S[t],tags[t])
                   if not v:break
                w+=v
             X[K]=w
          P0[i]=X[K]
        rows.append(P0)
     floor=sum(nmod_mat(B,C,[mod(w)for w in P0],prime).rank()for P0 in rows)
     if not exact and floor>=63:return floor,None,None
     M=[fmpq_mat(B,C,R)for R in rows];el=[Q0.rank()for Q0 in M]
     assert U*fmpq_mat(rows)==Goal
     return sum(el),M,el
  zero=[('eval',0,0)]*dim
  assert scan(zero,True)[0]==63
  options=[ [('pole',a,b)for a,b in product((-1,0,1),repeat=2)]+[('infinity',0,0),('eval',2,0)]
             if s else [('infinity',a,b)for a,b in product((-1,0,1),repeat=2)]+[('eval',1,0),('eval',-1,0)] for s in sign]
  probes=0;best=63;cert=[];hist=Counter()
  for k in range(1,depth+1):
     for inds in combinations(range(dim),k):
        for vals in product(*(options[i]for i in inds)):
           t=zero.copy()
           for i,v in zip(inds,vals,strict=True):t[i]=v
           rank,M,el=scan(t);probes+=1;hist[rank]+=1
           if rank<best:
              assert M is not None
              V0,X0=shape_back(q,M,Groups,N);assert check_q(V0,unpack(V0,X0))
              best=rank;dest=f'3x3x9_m{rank}_Q_F224-multivar-laurent.txt.gz';h=put(p/dest,V0,rank,iter(X0))
              a=dict(params=t,rank=rank,group_ranks=el,archive=dest,raw_sha=h);cert.append(a);print('improved',a,flush=True)
        a=dict(source=J['source'],direction_ids=rec['ids'],rank_floor_histogram=hist,checked=probes,physical_improvements=cert,best=best,seconds=time.perf_counter()-t0,scope='Tensor product of linear functionals on rational coordinate functions, each sends constant 1 to 1. Separable evaluation/finite-part/selected polar reweights across finitely many parameter strata. Modular rank is only a lower screen for each rational candidate; exact replay for any claimed gain.')
        (p/f'F224-d{dim}-MULTIVARIATE-LAURENT-RECOMBINATION.json').write_text(json.dumps(a,indent=2)+chr(10));print('checked',inds,probes,'best',best,time.perf_counter()-t0,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
