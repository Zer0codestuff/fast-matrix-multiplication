"""Exact common-factor unimodular term gauges, selected by a signed-CSE arithmetic ledger."""
from collections import defaultdict,Counter
from itertools import product,combinations
from fractions import Fraction
from pathlib import Path
import json,time,sys,gzip,hashlib
from flint import fmpq
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F68_block_channel_transfer_scout import check_q
from F04_materialize_grouped_outer import put
from F206_rational_pencil_arithmetic_optimizer import compute
from merge_weighted_pairs_exact import load,read
from compose_E20_exact_rectangular import pack
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def scores(T):
   L=list(zip(*T,strict=True));return compute(*L)
def norm(A):
   a=next(x for x in A if x);return tuple(x/a for x in A),a
def mix(T,axis,i,j,G,si,sj):
   a,b,c,d=G;ds=a*d-b*c;k,l=[t for t in range(3)if t!=axis]
   W=[list(T[i]),list(T[j])];B,C=W[0][k],W[1][k];X,Y=W[0][l],W[1][l]
   W[0][k]=[a*x+b*y for x,y in zip(B,C,strict=True)];W[1][k]=[c*x+d*y for x,y in zip(B,C,strict=True)]
   W[0][l]=[(d*x-c*(sj/si)*y)/ds for x,y in zip(X,Y,strict=True)]
   W[1][l]=[(-b*(si/sj)*x+a*y)/ds for x,y in zip(X,Y,strict=True)]
   U=T[:];U[i],U[j]=W
   return U

def gls():
   seen=set()
   for a,b,c,d in product(range(-2,3),repeat=4):
      if abs(a*d-b*c)!=1 or abs(a)+abs(b)+abs(c)+abs(d)>5:continue
      A=(a,b)if a>0 or a==0 and b>0 else(-a,-b)
      B=(c,d)if c>0 or c==0 and d>0 else(-c,-d)
      C0=tuple(sorted((A,B)))
      if C0 in seen or set(C0)=={(1,0),(0,1)}:continue
      seen.add(C0);yield tuple(v for L in C0 for v in L)
def witness(T,q,name):
    X=[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(V)if w}for V in S)) for S in T if all(any(L)for L in S)]
    Q,Z=pack(q,X);assert check_q(Q,unpack(Q,Z))
    return put(p/name,Q,len(Z),iter(Z))
def get(path):
   if path.endswith('.txt.gz'):
      with gzip.open(path,'rt')as f:q,n=load(f);Z=list(map(read,f));assert len(Z)==int(n);q=tuple(map(int,q))
   else:q,Z=exported(ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/path)
   T=[[V.entries()for V in U]for U in unpack(q,Z)];assert len(T)==63;return q,T

def run(path,passes):
    q,T=get(path);assert check_q(q,unpack(q,[(Fraction(1),tuple(tuple((i,Fraction(str(w)))for i,w in enumerate(R)if w)for R in U))for U in T]))
    init,na0,sc0=scores(T);best=init;R=[];t0=time.perf_counter();GL=list(gls());print('initial',best,na0,sc0,'local gauges',len(GL),flush=True)
    for k in range(passes):
      H=[]
      for axis in range(3):
         G=defaultdict(list)
         for i,U in enumerate(T):
            key,s=norm(U[axis]);G[key].append((i,s))
         for x in G.values():
            if len(x)>1:
               for (i,s),(j,t)in combinations(x,2):H.append((axis,i,j,s,t))
      gain=None;b1=best;tested=0
      for ax,i,j,s,u in H:
         for G in GL:
            Z=mix(T,ax,i,j,G,s,u);v,na,ns=scores(Z);tested+=1
            if (sum(v),v)>=(sum(b1),b1):continue
            gain=(Z,dict(iteration=k,axis=ax,group=(i,j),matrix=G,cost=v,naive=na,scales=ns));b1=v
      print('round',k,'tested',tested,'best',b1,'seconds',time.perf_counter()-t0,flush=True)
      if not gain:break
      T,rr=gain;best=b1;name=f'3x3x9_m63_Q_F208-local-gl2-{b1[0]}-{b1[1]}.txt.gz';rr['archive']=name;rr['raw_sha']=witness(T,q,name);R.append(rr)
      (p/'F208-3x3x9-LOCAL-GL2-ARITHMETIC-CERTIFICATE.json').write_text(json.dumps(dict(start=path,before=init,after=best,steps=R,scope='Same signed shared-pair compiler with cached scales applied to the specified raw source and each independently exact common-factor GL2 gauge. Constructive arithmetic counts, not optimized global circuit minima.',seconds=time.perf_counter()-t0),indent=2)+chr(10));print(rr,flush=True)
if __name__=='__main__':run(sys.argv[1]if len(sys.argv)>1 else 'naive_addition_reduced_ZT/3x3x9_m63_c411_ZT.json',int(sys.argv[2])if len(sys.argv)>2 else 4)
