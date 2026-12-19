"""Exact whole-group channel compression with integral Hermite lifting on D58-D62 Z charts."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,accumulate
import json,sys,time,hashlib
from pathlib import Path
from sympy import Matrix,eye
from sympy.matrices.normalforms import hermite_normal_form
from audit_D57_common_group_missing_axis import Q,A,D,groups,S
from audit_D57_common_group_missing_axis_two_shears import exact
from audit_E_F03_common_factor import profile
from audit_D43_materialize_dyadic_6d_witness import save,orient
from audit_D57_materialize_missing_axis_shear import group_maps,emit
from audit_D51_materialize_integral import dense,pbase
P={('_'.join(p.name.split('_')[:2])):p for b in (pbase/'Z',pbase/'ZT',pbase.parent/'known/avivorly')for p in b.glob('*.json')}
def key(K,r):return 'x'.join(map(str,sorted(K)))+f'_m{r}'
INT=json.loads((D/'audit_D51_integer_full_two_levels_cap48_result.json').read_text());Z=dict(zip(((a,b,c)for a in range(1,49)for b in range(a,49)for c in range(b,49)),map(int,(D/'audit_D51_integer-closure-two-level-cap48.txt').read_text().split()),strict=True))
shape=lambda r:tuple(sorted(r))

def columns(K,M):
 a,b,c=K;B=defaultdict(lambda:[0]*c);C=defaultdict(lambda:[0]*c)
 for i in range(c):
  for y in range(b):
   for j,w in M[1][y*c+i]:B[y,j][i]+=w
  for x in range(a):
   for j,w in M[2][i*a+x]:C[x,j][i]+=w
 bm=sorted(B);cm=sorted(C);return (bm,cm), Matrix([B[k]for k in bm]),Matrix([C[k]for k in cm])

def basis(A):
 H=hermite_normal_form(A);Q=tuple(H.T.rref()[1]);C=H.extract(Q,range(H.cols)).inv()*A.extract(Q,range(A.cols));assert all(v.q==1 for v in C)and H*C==A
 return H,C

def compress(K,M):
 (bm,cm),B,C=columns(K,M);Bl,X=basis(B);Cl,Y=basis(C);D=X*Y.T;r=D.rank();a,b,c=K
 if r>=c:return K,M,dict(before=c,after=c,B_rank=Bl.cols,C_rank=Cl.cols)
 U,V=basis(D);B0=Bl*U;C0=Cl*V.T;assert B0*C0.T==B*C.T and U*V==D
 X0=[[]for _ in range(b*r)];Y0=[[]for _ in range(r*a)]
 for h,(i,j)in enumerate(bm):
  for x in range(r):
   if (v:=B0[h,x]):X0[i*r+x].append((j,int(v)))
 for h,(i,j)in enumerate(cm):
  for x in range(r):
   if (v:=C0[h,x]):Y0[x*a+i].append((j,int(v)))
 return (a,b,r),(M[0],X0,Y0),dict(before=c,after=r,B_rank=Bl.cols,C_rank=Cl.cols,coefficient_entries=len(bm)*len(cm))

def chart(J):
 if 'ga_matrices'in J:G=[Matrix(x)for x in J['ga_matrices']]
 elif 'ga_full'in J:G=[eye(2),eye(4),Matrix(J['ga_full'])]
 else:
  G=[Matrix(J.get('A_gauge',eye(2))),Matrix(J.get('B_gauge',eye(4))),eye(7)];i,j,t,w=J.get('C_shear_wide_mask',J.get('shear_and_wide_mask'));t=F(t);assert t.denominator==1
  if t:G[2][i,j]=int(t)
 I=[x.inv()for x in G];T=[]
 for U in A:
  X=[Matrix(Q[j],Q[(j+1)%3],lambda a,b: U[j].get((a,b),0))for j in range(3)];Y=[I[j]*X[j]*G[(j+1)%3]for j in range(3)];assert all(k.q==1 for A in Y for k in A)
  T.append(tuple({(a,b):F(str(S[a,b]))for a,b in product(range(S.rows),range(S.cols))if S[a,b]}for S in Y))
 assert exact(T)==3136
 return T

def run(cert):
 J=json.loads(cert.read_text());M=tuple(J['orientation']);W=J['partitions'];offs=[list(accumulate((0,*x)))for x in W];T=chart(J);V=profile(T,W);N={};O=[];L=[];t=time.time();b0=J.get('actual_rank',J['rank'])
 for g in groups:
  K,X=group_maps(T,g,W,offs,M,V);K0,X0,Y=compress(K,X);m=next(r for q,n,r in J['leaf_histogram']if tuple(q)==K);r=Z[shape(K0)]
  if K0==K or r>=m or key(K0,r)not in P:K0,X0,r=K,X,m
  if K0 not in N:
   p=P[key(K0,r)];N[K0]=(orient(dense(p),K0)[1],str(p.relative_to(pbase.parent)),hashlib.sha256(p.read_bytes()).hexdigest())
  C,p,sha=N[K0];assert len(C)==r;L.append((K0,X0,C));O.append(dict(pair=g,old_dims=K,compressed_dims=K0,original_field_rank=m,selected_field_rank=r,source=p,sha256=sha,exact_compact_rank=Y));
 n=sum(z['selected_field_rank']for z in O);U=dict(shape=M,before=b0,recipe=n,new=b0-n,groups=O,source_cert=cert.name,seconds=time.time()-t,any_compact_support_gain=sum(z['exact_compact_rank']['before']>z['exact_compact_rank']['after']for z in O));
 if n<b0:
  H=[]
  for K,X,C in L:H.extend(emit(C,X,skip_zero=True))
  assert all(w.denominator==1 for w,V in H);n0=len(H);name='x'.join(map(str,M))+f'_m{n0}_Z_D69-integer-channel';U['artifact']=name+'.txt.gz';U['active']=n0;U['sha256_uncompressed']=save(D/U['artifact'],M,n0,iter(H))
 (D/('audit_D69_'+('x'.join(map(str,M)))+'_result.json')).write_text(json.dumps(U,indent=2)+'\n');print({k:v for k,v in U.items()if k!='groups'},flush=True)
if __name__=='__main__':
 for s in sys.argv[1:]:run(D/s)
