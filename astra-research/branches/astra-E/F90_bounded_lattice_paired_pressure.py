"""Finite state pressure certificates for latent aspect 2^K, with exact integer replay."""
from collections import Counter, defaultdict
from decimal import Decimal,localcontext
from fractions import Fraction as Q
from pathlib import Path
import math,json,sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigs
from scipy.optimize import brentq
from F84_multileg_convex_group_atlas import components,norm
p=Path(__file__).parent

def increment(z,i):
   x=list(z);x[i]+=1;x.sort();return x[1]-x[0],x[2]-x[0]

def graph(K,C):
   R={(0,0):None};todo=[(0,0)];U={}
   for h in todo:
      z=(0,*h);F=[increment(z,i)for i in range(3)];allowed=[q[-1]<=K for q in F];V=Counter();menu=[]
      for j in range(3):
         E=[i for i in range(3)if i!=j and allowed[i]]
         if allowed[j] and (not E or (len(E)==1 and (z[j],j)<(z[E[0]],E[0]))):E=[j]
         menu.append(tuple(E));
         for i in E:V[F[i]]+=C[j]
      assert V and all(q[1]<=K for q in V);U[h]=(dict(V),menu)
      for q in V:
         if q not in R:R[q]=None;todo.append(q)
   S=sorted(R);idx={x:i for i,x in enumerate(S)};A=[];B=[];W=[];m=[]
   for j,h in enumerate(S):
      for q,v in U[h][0].items():A.append(j);B.append(idx[q]);W.append(v)
      m.append(sum(U[h][0].values()))
   return S,idx,U,csr_matrix((W,(A,B)),shape=(len(S),len(S))),np.array(m,dtype=np.int64)

def solve(N,R,K,lim,shape):
   S,idx,U,A,m=graph(K,lim);Npow=3*(N.bit_length()-1);d=R-2*m;assert d.min()>0
   def ev(x,vec=False):
      C=A.multiply((x/(x**Npow-d))[:,None]).tocsr()
      if len(S)<=25:
         a,B=np.linalg.eig(C.toarray());j=np.argmax(a.real);u=a[j];v=B[:,j]
      else:
         a,B=eigs(C,1,which='LR',v0=np.ones(len(S)),tol=1e-12,maxiter=30000);u=a[0];v=B[:,0]
      if vec:
         w=np.real(v);w*=np.sign(w[0]);assert np.min(w)>0
         return w
      return u.real-1
   # Need x above every diagonal threshold. At x=2 each row's full pressure <1.
   x=brentq(ev,(max(d)+0.01)**(1/Npow),2,xtol=5e-15);u=ev(x,True);u=[int(round(v/min(u)*10**17))for v in u];assert min(u)>0
   L=[sum(v*u[idx[q]]for q,v in U[h][0].items())for h in S];base=10**30;save=base**(Npow-1)
   def ok(x):
      a=x**Npow;b=base**Npow;z=x*save
      return all((a-int(w)*b)*v>=z*g for v,w,g in zip(u,d,L,strict=True))
   lo,hi=int(x*base)-base//10**8,int(x*base)+base//10**8
   assert not ok(lo) and ok(hi)
   while hi-lo>1:
      m0=(hi+lo)//2
      if ok(m0):hi=m0
      else:lo=m0
   assert ok(hi)
   with localcontext() as ctx:
      ctx.prec=34;omega=3*(Decimal(hi)/Decimal(base)).ln()/Decimal(2).ln()
   V=[dict(type=h,menu=U[h][1],paired_count=int(m[j]),next=[[q,n]for q,n in U[h][0].items()],weight=str(u[j]))for j,h in enumerate(S)]
   return dict(aspect_cap_ideal=2**K,levels=K,shape=shape,rank=R,type_count=len(S),certified_upper_root=f'{hi}/{base}',certified_exponent_upper=str(omega),rational_vector_nonzero_entries=len(u),states=V)

def run(n):
 J=json.loads((p/f'F88-LITA-{n}-EXACT-COMMON-FACTOR-RESTRICTIONS.json').read_text());R=J['actual_base'];G=defaultdict(list)
 for H in J['all_nonsingleton_projective_classes']:
    assert len(H['ids'])==2
    G[sum(1<<int(i)for i in H['ids'])].append((H['mode']+2)%3)
 assert all(len(a)==1 for a in G.values());W={g:x[0]for g,x in G.items()};M=[0]*3
 for w,T in components(norm(W)):
    assert w.bit_count()==4 and len(T)==3 and {W[x]for x in T}=={0,1,2}
    s=[v for v in T if sum(bool(u&v)for u in T)==3];assert len(s)==1
    m=s[0];E=[x for x in T if x!=m];assert not E[0]&E[1]
    M[W[m]]+=1
 print('three classes by middle color',M,flush=True)
 L=[]
 for K in map(int,sys.argv[2:]):
   Q=solve(n,R,K,M,J['shape']);L.append(Q);print({a:b for a,b in Q.items()if a!='states'},flush=True)
   (p/f'F90-LITA-{n}-BOUNDED-LATTICE-PAIR-PRESSURE.json').write_text(json.dumps(dict(source=J['source'],source_sha=J['rawsha'],middle_colour=M,cases=L),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
