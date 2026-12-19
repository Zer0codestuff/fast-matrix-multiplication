"""Reconstruct the modular tangent basis and replay every column over rational integers."""
from collections import defaultdict,Counter
from itertools import product
from fractions import Fraction
from math import isqrt,lcm
import json,time,sys,hashlib
from flint import nmod_mat,fmpq_mat,fmpq
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F68_block_channel_transfer_scout import check_q
from F40_cross_group_rank_substitution import cols,rows,try_column
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def rr(z,p):
  if not z:return Fraction()
  a,b,x,y=p,z,0,1;bound=isqrt((p-1)//2)
  while abs(b)>bound:
     w=a//b;a,b=b,a-w*b;x,y=y,x-w*y
  if not y or abs(y)>bound:raise ValueError((z,p,b,y))
  z0=Fraction(b,y);assert (z0.numerator-z*z0.denominator)%p==0
  return z0

def jac_columns(q,T):
 d=[q[k]*q[(k+1)%3]for k in range(3)];n0=sum(d);n=len(T);N=n0*n;V=d[0]*d[1]*d[2]
 src=[[[(i,Fraction(str(w)))for i,w in enumerate(S.entries())if w]for S in t]for t in T]
 R=[];O=[0,d[0],d[0]+d[1]]
 for h,W in enumerate(src):
  for j in range(3):
    u,v=[k for k in range(3)if k!=j]
    R0=[[]for _ in range(d[j])]
    for (a,x),(b,y) in product(W[u],W[v]):
       z=[0,0,0];z[u]=a;z[v]=b;c=x*y
       for j0 in range(d[j]):
          z[j]=j0;R0[j0].append(((z[0]*d[1]+z[1])*d[2]+z[2],c))
    R.extend(R0)
 assert len(R)==N
 return V,R

def rational_lift(q,T,prime):
 V,R=jac_columns(q,T);N=len(R);M=nmod_mat(V,N,prime)
 for j,L in enumerate(R):
    for i,w in L:M[i,j]=w.numerator*pow(w.denominator,-1,prime)%prime
 print('matrix',V,N,'nonzero',sum(map(len,R)),flush=True)
 J,k=M.nullspace();del M;assert k>0
 print('modular nullity',k,flush=True)
 D=lcm(*(c.denominator for A in R for _,c in A));Ri=[[(i,int(D*w))for i,w in A]for A in R]
 H=[];called=0;C=Counter();digest=hashlib.sha256()
 for j in range(k):
   z=[(i,rr(a,prime))for i in range(N)if (a:=int(J[i,j]))];assert len(z)>0
   lhs=defaultdict(int);D0=lcm(*(x.denominator for i,x in z))
   for i,x in z:
      e=int(D0*x)
      for u,v in Ri[i]:lhs[u]+=v*e
   assert not any(lhs.values()),(j,len(z),sum(w!=0 for w in lhs.values()))
   called+=len(lhs);C.update([len(z)]);digest.update((';'.join(f'{a}:{b}'for a,b in z)+'\n').encode());H.append(z)
 print('exact lifted tangent',k,'equation aggregate',called,'nonzero histogram',sorted(C.items()),flush=True)
 return H,dict(prime=prime,nullity=k,rank=N-k,exact_nontrivial_rows=called,sparsity_hist=C,basis_hash=digest.hexdigest())

def run(path,prime):
 f=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/path;q,Z=exported(f);T=unpack(q,Z);assert check_q(q,T);t=time.perf_counter();H,cert=rational_lift(q,T,prime)
 d=[q[k]*q[(k+1)%3]for k in range(3)];s=sum(d);n=len(T);K=fmpq_mat(n*s,len(H))
 for j,U in enumerate(H):
    for i,w in U:K[i,j]=fmpq(str(w))
 D=[]
 for g,V in enumerate(T):
    A=rows(K,list(range(g*s,(g+1)*s)));v=fmpq_mat([[-w]for w in V[0].entries()]+[[0]]*(d[1]+d[2]))
    u=try_column(A,v);D.append(dict(pivot=g,projection_rank=A.rank(),admits_infinitesimal_delete=u is not None,coefficients=[]if u is None else [(a,str(b))for a,b in u]))
 R=dict(source=path,shape=q,exact_Brent=(q[0]*q[1]*q[2])**2,certificate=cert,delete_scan=D,tangent=[[(a,str(b))for a,b in v]for v in H],seconds=time.perf_counter()-t,scope='Complete rational tangent basis: modular rank lower, rational reconstruction of independent kernel columns and every sparse Jacobian row checked. Per-term deletion projection is necessary only for exact rank-one-line replaces; a positive tangent projection alone is not an exact tensor solution.')
 f0=p/f'F193-3x3x9-{f.stem}-EXACT-TANGENT-LIFT.json';f0.write_text(json.dumps(R,separators=(',',':'))+'\n')
 print('exact null',cert,'infinitesimal delete witnesses',sum(w['admits_infinitesimal_delete']for w in D),'records',len(D),'seconds',R['seconds'],flush=True)
if __name__=='__main__':run(sys.argv[1]if len(sys.argv)>1 else 'Z/3x3x9_m63_Z.json',int(sys.argv[2])if len(sys.argv)>2 else 65521)
