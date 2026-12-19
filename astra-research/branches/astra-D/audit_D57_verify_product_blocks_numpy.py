"""Independent exact product-block replay of D57 physical archive, every sparse factor and rational weight."""
from pathlib import Path
from itertools import product,accumulate,permutations
from collections import defaultdict,Counter
from fractions import Fraction as F
from math import prod
import gzip,hashlib,json,time,sys
import numpy as np
from audit_E_F03_common_factor import E,D,extract

P=Path(sys.argv[1])if len(sys.argv)>1 else D/'32x64x59_m54384_Q_D57-ragged-missing-axis-shear.txt.gz'
J=json.loads(P.with_name(P.name.removesuffix('.txt.gz')+'-certificate.json').read_text());Q=(2,4,7);W=J.get('partitions',J.get('widths'));M=tuple(J.get('orientation',J.get('shape')));OFF=[list(accumulate((0,*x)))for x in W];STEP=48
OUT=D/('audit_D67_verify_product_blocks_numpy_result.json' if 'D67-' in P.name else 'audit_D64_verify_product_blocks_numpy_result.json' if 'D64-' in P.name else 'audit_D62_verify_product_blocks_numpy_result.json' if 'D62-' in P.name else 'audit_E_F12S_verify_product_blocks_numpy_result.json' if len(sys.argv)>1 else 'audit_D57_verify_product_blocks_numpy_result.json')

def parse(l,d):
 a=np.fromstring(l.decode('ascii'),sep=' ',dtype=np.int64);w=F(int(a[0]),int(a[1]));n=2;U=[]
 for j in range(3):
  k=int(a[n]);assert k>0;y=a[n+1:n+2*k+1].reshape((k,2));assert len(y)==k and int(y[-1,0])<d[j]*d[(j+1)%3] and y[:,1].all()and (np.diff(y[:,0])>0).all();U.append(y);n+=1+2*k
 assert len(a)==n
 return w,U

def read(p,K,sha):
 h=hashlib.sha256();V=[];L=[]
 with gzip.open(p,'rb')as f:
  x=f.readline();h.update(x);a=x.decode().split();H=tuple(map(int,a[1:4]));assert a[0]=='FMMQ1' and sorted(H)==sorted(K);r=int(a[-1]);c=0
  arr=[np.zeros((r,H[j]*H[(j+1)%3]),dtype=np.int64)for j in range(3)]
  for x in f:
   h.update(x);w,U=parse(x,H);L.append(w)
   for j,S in enumerate(U):arr[j][c,S[:,0]]=S[:,1]
   c+=1
 assert c==r and sha==h.hexdigest()
 O=[X.reshape((r,H[j],H[(j+1)%3]))for j,X in enumerate(arr)]
 perm=next(p for p in permutations(range(3))if tuple(H[i]for i in p)==K);return L,[O[a]if (a+1)%3==b else O[b].transpose((0,2,1)) for a,b in zip(perm,perm[1:]+perm[:1],strict=True)]

def exact_outer():
 T,sha=extract(J.get('outer_source',J.get('source')),Q);X=[];C=defaultdict(int)
 # Parse exact integer gauge separately and use a plain scalar matrix product here.
 if 'ga_full' in J:
  from sympy import Matrix
  G0=Matrix(J['ga_full']);G=[[int(x)for x in r]for r in G0.tolist()];I=[[int(x)for x in r]for r in G0.inv().tolist()];assert abs(G0.det())==1 and all(v.q==1 for v in G0)
 for a,b,c in T:
  # Independent raw gauge application, expanding B*G and G^{-1}*C directly.
  B=dict(b);Y=dict(c)
  if 'ga_matrices' in J:
   from sympy import Matrix
   Gt=[Matrix(g)for g in J['ga_matrices']];It=[g.inv()for g in Gt];assert all(abs(g.det())==1 and all(x.q==1 for x in g)for g in Gt)
   K0=[[[int(v)for v in t]for t in g.tolist()]for g in Gt];X0=[[[int(v)for v in t]for t in g.tolist()]for g in It]
   O=[]
   for j,S in enumerate((a,b,c)):
    k=(j+1)%3;Z={(i,h):sum(X0[j][i][u]*S.get((u,v),0)*K0[k][v][h]for u in range(Q[j])for v in range(Q[k]))for i,h in product(range(Q[j]),range(Q[k]))};O.append({u:v for u,v in Z.items()if v})
   a,B,Y=O
  elif 'ga_full' in J:
   B={(i,k):sum(b.get((i,l),0)*G[l][k]for l in range(7))for i,k in product(range(4),range(7))}
   Y={(i,k):sum(I[i][l]*c.get((l,k),0)for l in range(7))for i,k in product(range(7),range(2))}
  elif (g:=J.get('ga')):
   h,k,q=g['row'],g['col'],F(g['t']);assert q.denominator==1;q=int(q)
   for i in range(Q[1]):B[i,k]=b.get((i,k),0)+q*b.get((i,h),0)
   for i in range(Q[0]):Y[h,i]=c.get((h,i),0)-q*c.get((k,i),0)
  B={k:v for k,v in B.items()if v};Y={k:v for k,v in Y.items()if v};X.append((a,B,Y))
  for (i,u),(j,v),(k,w) in product(a.items(),B.items(),Y.items()):C[i,j,k]+=u*v*w
 assert {k:v for k,v in C.items()if v}=={((i,j),(j,k),(k,i)):1 for i,j,k in product(*map(range,Q))}
 return X

def group_batch(T,g,K,clip,L):
 c=len(L[0]);F0=[np.zeros((c,M[j],M[(j+1)%3]),dtype=np.int64)for j in range(3)]
 s0=T[g[0]][0];a0=s0[min(s0)];s0={k:F(v,a0)for k,v in s0.items()};S=[]
 for z in g:
  t=T[z][0];a=t[min(t)];assert {k:F(v,a)for k,v in t.items()}==s0;S.append(a)
 for (i,j),v in s0.items():
  assert v.denominator==1
  n=min(W[0][i],K[0]);m=min(W[1][j],K[1]);F0[0][:,OFF[0][i]:OFF[0][i]+n,OFF[1][j]:OFF[1][j]+m]+=int(v)*L[0][:,:n,:m]
 off=0
 for z,s in zip(g,S,strict=True):
  n0,n1,n2=clip[z]
  for (i,j),v in T[z][1].items():
   n=min(W[1][i],n1);m=min(W[2][j],n2);F0[1][:,OFF[1][i]:OFF[1][i]+n,OFF[2][j]:OFF[2][j]+m]+=v*L[1][:,:n,off:off+m]
  for (i,j),v in T[z][2].items():
   n=min(W[2][i],n2);m=min(W[0][j],n0);F0[2][:,OFF[2][i]:OFF[2][i]+n,OFF[0][j]:OFF[0][j]+m]+=v*s*L[2][:,off:off+n,:m]
  off+=n2
 assert off==K[2]
 return [x.reshape((c,-1))for x in F0]

if __name__=='__main__':
 t=time.time();T=exact_outer();clip=[tuple(min(max(W[j][a]for a,b in u[j]),max(W[j][b]for a,b in u[(j-1)%3]))for j in range(3))for u in T];L={};seen=set();rows=0;h=hashlib.sha256();Z=[]
 with gzip.open(P,'rb')as f:
  z=f.readline();h.update(z);a=z.decode().split();assert a[0]=='FMMQ1' and tuple(map(int,a[1:]))==(*M,J['rank'])
  for x in J['groups']:
   g=x.get('pair',x.get('group'));K=tuple(x.get('leaf_dims',x.get('dims')));assert x.get('axis',0)==0;assert not seen.intersection(g);seen.update(g);assert K==(max(clip[i][0]for i in g),max(clip[i][1]for i in g),sum(clip[i][2]for i in g));
   if 'raw_widths'in x:assert [clip[i]for i in g]==[tuple(x)for x in x['raw_widths']]
   if K not in L:
    name,sha=x.get('types',(x.get('source'),x.get('sha256')));path=E/name
    if not path.exists():path=D.parents[2]/name
    L[K]=read(path,K,sha)
   w,V=L[K];N=len(w);assert N==x['active']
   # Explicit coarse integer bound for signed int64 batch accumulators.
   b=max(abs(z)for i in g for A in T[i]for z in A.values());B=max(int(np.abs(A).max())for A in V);assert 2*b*b*B<1<<63
   for s in range(0,N,STEP):
    z=min(N,s+STEP);Y=group_batch(T,g,K,clip,[A[s:z]for A in V]);
    for i in range(z-s):
     l=f.readline();assert l;h.update(l);ww,U=parse(l,M);ratio=1
     for j in range(3):
      a=Y[j][i];N0=np.flatnonzero(a);assert np.array_equal(U[j][:,0],N0),(g,K,s+i,j,len(N0),len(U[j]),N0[:8],U[j][:8,0]);q=int(a[N0[0]]);p=int(U[j][0,1]);assert q%p==0;c=q//p
      assert max(abs(int(U[j][:,1].min())),abs(int(U[j][:,1].max())))*abs(c)<1<<63
      assert np.array_equal(a[N0],U[j][:,1]*c);ratio*=c
     assert ww==w[s+i]*ratio;rows+=1
   Z.append(dict(pair=g,leaf_dims=K,checked=N));print(g,K,rows,time.time()-t,flush=True)
  assert not f.readline()
 assert h.hexdigest()==J['sha256_uncompressed'] and seen==set(range(46)) and rows==J['rank']
 O=dict(shape=M,rank=rows,exact_outer_coefficients=3136,original_leaf_sha256=[x.get('types',(None,x.get('sha256')))[1]for x in J['groups']],all_archive_factors_and_weights_exact=rows,group_records=Z,scope='independent complete physical term replay by dense blocked integer scatter plus rational weight equality; with exact outer, algebraic ragged concatenation and independently exact pinned leaves this proves all tensor coefficients without explicitly expanding its many coefficient updates',artifact_sha256=h.hexdigest(),seconds=time.time()-t)
 OUT.write_text(json.dumps(O,indent=2)+'\n');print({k:v for k,v in O.items()if k not in ('group_records','original_leaf_sha256')},flush=True)
