"""Exactly reduce active products via local leaf coordinate permutations after ragged substitution."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product,permutations,combinations,accumulate
from pathlib import Path
import hashlib,sys,json,time
import numpy as np
from sympy import Matrix,eye
from audit_D57_common_group_missing_axis import Q,A,D,groups,S
from audit_D57_common_group_missing_axis_two_shears import exact
from audit_E_F03_common_factor import profile
from audit_D43_materialize_dyadic_6d_witness import save,orient
from audit_D57_materialize_missing_axis_shear import group_maps,emit
from audit_D51_materialize_integral import dense,pbase
P={('_'.join(p.name.split('_')[:2])):p for b in (pbase/'Z',pbase/'ZT',pbase.parent/'known/avivorly')for p in b.glob('*.json')}

def gauge_candidates(n):
 c=list(range(n));S={tuple(c)}
 if n<=5:return list(permutations(c))
 for i,j in combinations(c,2):
  d=c[:];d[i],d[j]=d[j],d[i];S.add(tuple(d))
 for d in (c,c[::-1]):
  for i in c:S.add(tuple(d[i:]+d[:i]))
 return list(sorted(S))

def compress(K,T,M):
 H=[]
 for j in range(3):
  q=K[j]*K[(j+1)%3];C=sorted({i for X in M[j]for i,w in X});I={r:i for i,r in enumerate(C)};B=np.zeros((q,len(C)),dtype=np.int64);A=np.zeros((len(T),q),dtype=np.int64)
  for i,X in enumerate(M[j]):
   for r,v in X:B[i,I[r]]=v
  for i,(w,U) in enumerate(T):
   for k,v in U[j]:A[i,k]=v
  # Select independent exact image-test columns; equality of original image annihilator follows.
  rows=[list(map(int,row))for row in B.tolist()];C0=Matrix(rows).rref()[1];B=B[:,C0];m=int(np.abs(A).max(initial=0));n=int(np.abs(B).max(initial=0));assert m*n*q<1<<63
  H.append((A,B))
 return H

def solve(K,T,M):
 C=compress(K,T,M);U=[gauge_candidates(j)for j in K];G=[tuple(range(k))for k in K]
 def live(j,a,b):
  A,B=C[j];k=(j+1)%3;I=np.array(a,dtype=np.int64)[:,None]*K[k]+np.array(b,dtype=np.int64)[None,:];V=A@B[I.ravel()];return np.any(V,axis=1)
 L=[live(j,G[j],G[(j+1)%3])for j in range(3)];n0=int(np.count_nonzero(L[0]&L[1]&L[2]));n=n0;steps=[]
 for sweep in range(10):
  stop=True
  for j in range(3):
   a,b=(j-1)%3,(j+1)%3;g0=G[j];v0,v1=L[a],L[j]
   for p in U[j]:
    g=tuple(G[j][x]for x in p);f0=live(a,G[a],g);f1=live(j,g,G[b]);m=int(np.count_nonzero(f0&f1&L[b]))
    if m<n:n=m;g0=g;v0=f0;v1=f1
   if g0!=G[j]:G[j]=g0;L[a]=v0;L[j]=v1;stop=False;steps.append((j,n))
  if stop:break
 else:raise RuntimeError('coordinate descent did not stabilize')
 return n0,n,G,steps

def permute(K,T,G):
 for w,U in T:
  V=[]
  for j,X in enumerate(U):
   k=(j+1)%3;q=K[k];V.append(tuple(sorted((G[j][i//q]*q+G[k][i%q],z)for i,z in X)))
  yield w,tuple(V)

def run(cert):
 J=json.loads(cert.read_text());M=tuple(J['orientation']);G0=Matrix(J.get('A_gauge',eye(2)));G1=Matrix(J.get('B_gauge',eye(4)));G2=eye(7)
 if 'C_shear_wide_mask'in J:i,j,v,m=J['C_shear_wide_mask']
 else:i,j,v,m=J['shear_and_wide_mask']
 if F(v):G2[i,j]=int(F(v));assert F(v).denominator==1
 G=[G0,G1,G2];I=[x.inv()for x in G];T=[]
 for U in A:
  U0=[Matrix(Q[j],Q[(j+1)%3],lambda a,b: U[j].get((a,b),0))for j in range(3)];V=[I[j]*U0[j]*G[(j+1)%3]for j in range(3)]
  T.append(tuple({(a,b):F(str(S[a,b]))for a,b in product(range(S.rows),range(S.cols))if S[a,b]}for S in V))
 assert exact(T)==3136
 W=J['partitions'];B=[list(accumulate((0,*x)))for x in W];V=profile(T,W);N={};O=[];L=[];t=time.time()
 for g in groups:
  K,X=group_maps(T,g,W,B,M,V)
  if K not in N:
   m=next(r for q,n,r in J['leaf_histogram']if tuple(q)==K);p=P['x'.join(map(str,sorted(K)))+f'_m{m}'];F0,C=orient(dense(p),K);assert F0==K and m==len(C);N[K]=(C,str(p.relative_to(pbase.parent)),hashlib.sha256(p.read_bytes()).hexdigest())
  C,p,sha=N[K];r0,r,G,R=solve(K,C,X);O.append(dict(pair=g,leaf_dims=K,unchanged_active=r0,active_opt=r,Kron_axis_permutations=G,steps=R,source=p,sha256=sha));L.append((K,X,G,r));print(M,g,K,r0,r,time.time()-t,flush=True)
 b=sum(z['unchanged_active']for z in O);n=sum(z['active_opt']for z in O);assert b==J.get('actual_rank',J['rank'])
 U=dict(shape=M,before=b,after=n,new=b-n,groups=O,source_cert=cert.name,seconds=time.time()-t)
 if n<b:
  def rows():
   for K,X,G,r in L:
    n0=0
    for w,V in emit(permute(K,N[K][0],G),X,skip_zero=True):assert w.denominator==1;n0+=1;yield w,V
    assert n0==r
  name='x'.join(map(str,M))+f'_m{n}_Z_D66-leaf-isotropy';U['artifact']=name+'.txt.gz';U['sha256_uncompressed']=save(D/U['artifact'],M,n,rows())
 (D/('audit_D66_'+('x'.join(map(str,M)))+'_result.json')).write_text(json.dumps(U,indent=2)+'\n');print({k:v for k,v in U.items()if k!='groups'},flush=True)
if __name__=='__main__':
 for s in sys.argv[1:]:run(D/s)
