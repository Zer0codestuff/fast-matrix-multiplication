"""Independent exact matrix coefficient and same-A/B support cap replay of E F40 cross-group move."""
from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction as F
import json,sys,hashlib,time
from sympy import Matrix,zeros
from audit_E_F03_common_factor import E,D,extract

P=E/'F40-CROSS-GROUP-CHANNEL-46x92x82-f37323-add1.json';raw=P.read_bytes();J=json.loads(raw);S=min(J['results'],key=lambda t:t['rank']);Q=(2,4,7);r=J['axis_cut'];a0,b0,c0=J['shape'];assert r==5;T,hs=extract(J['source'],Q);Q0=J['groups'];

def flat(M):return Matrix(list(M))

def verify():
 t=time.time();A,B=[Matrix(x)for x in J['axes']];A0=A.inv();B0=B.inv();C=Matrix(S['gauge']);C0=C.inv();V=C[:,:r];U=C0[:r,:];W=J['widths'];old=[];norms=[];sizes=[];a_max=[];b_max=[]
 for i,j in Q0:
  Aold=[];M=zeros(4*r,r*2);ul=[];vl=[]
  for h in (i,j):
   X,Y,Z=[Matrix(Q[e],Q[(e+1)%3],lambda a,b:T[h][e].get((a,b),0))for e in range(3)]
   w=next(z for z in X if z);Aold.append(X/w);B1=Y*V;C1=U*Z;M+=w*flat(B1)*flat(C1).T
   X=A0*X*B;Y=B0*Y*C;Z=C0*Z*A
   ux=max(W[0][i]for i in range(2)if any(X[i,:]));vx=max(W[1][j]for j in range(4)if any(X[:,j]));ul.append(min(ux,max(W[0][i]for i in range(2)if any(Z[:,i]))));vl.append(min(vx,max(W[1][j]for j in range(4)if any(Y[j,:]))))
  assert Aold[0]==Aold[1];old.append(M);norms.append(Aold[0]);sizes.append((max(ul),max(vl)));a_max.append(ux);b_max.append(vx)
 assert all(M.rank()==k for M,k in zip(old,S['raw_ranks'],strict=True));new=old[:];summary=[]
 for c in S['changes']:
  i=c['pivot'];X=Matrix(c['left'])*Matrix(c['right']);assert X.rank()==1;old0=new[i];new[i]=new[i]+F(c['negative'])*X;assert old0.rank()==new[i].rank()+1
  H=norms[i]*F(c['negative'])
  for j,u in c['receivers']:
   assert j!=i;H+=norms[j]*F(u);new[j]=new[j]+F(u)*X
  assert H==zeros(2,4)
  for j,x,y in c['ranks']:assert new[j].rank()==y
  summary.append(dict(pivot=i,receivers=c['receivers'],exact_palette_dependence=True,raw_matrix_size=[20,10]))
 assert all(M.rank()==k for M,k in zip(new,S['new_ranks'],strict=True));assert len(S['factorization'])==23
 for i,((L,R),M)in enumerate(zip(S['factorization'],new,strict=True)):
  if M.rank()>0:assert Matrix(L)*Matrix(R)==M
  else:assert M==zeros(20,10)
 # Each high tensor is in independent (B block,C-high) × (C-high,A block) coordinates.
 GB=Matrix(4*r,4*r,lambda i,j: B0[i//r,j//r]if i%r==j%r else 0)
 GC=Matrix(r*2,r*2,lambda i,j:A[i%2,j%2]if i//2==j//2 else 0)
 support=[]
 for k,M in enumerate(new):
  Z=GB*M*GC;aa,bb=sizes[k];nad=[i for i in range(4) if bb<min(b_max[k],W[1][i])];ncd=[i for i in range(2) if aa<min(a_max[k],W[0][i])]
  assert all(not any(Z[i*r+j,:])for i,j in product(nad,range(r))), (k,nad)
  assert all(not any(Z[:,i*2+j])for i,j in product(range(r),ncd)), (k,ncd)
  support.append(dict(group=k,sizes=[aa,bb],rows_to_zero=[i*r+j for i,j in product(nad,range(r))],cols_to_zero=[i*2+j for i,j in product(range(r),ncd)]))
 for i,j in product(range(2),range(4)):
  assert sum((A[i,j]*(M-N)for A,M,N in zip(norms,old,new,strict=True)),zeros(20,10))==zeros(20,10)
 P0=dict(zip(((a,b,c)for a in range(1,97)for b in range(a,97)for c in range(b,97)),map(int,(D/'audit_E_F12_homogeneous_cap96.txt').read_text().split()),strict=True));rank0=sum(P0[tuple(sorted((a,b,2*(c0//7)+k)))]for (a,b),k in zip(sizes,S['raw_ranks'],strict=True));rank1=sum(P0[tuple(sorted((a,b,2*(c0//7)+k)))]for (a,b),k in zip(sizes,S['new_ranks'],strict=True));assert rank0==S['old'] and rank1==S['rank']
 O=dict(source=J['source'],shape=J['shape'],old=rank0,new=rank1,old_high_ranks=S['raw_ranks'],new_high_ranks=S['new_ranks'],whole_high_coefficients_exact=8*20*10,verified_group_coefficient_factorizations=len(sizes),verified_physical_crop_constraints=support,exact_rankone_moves=summary,input_sha256=hashlib.sha256(raw).hexdigest(),seconds=time.time()-t)
 (D/'audit_E_F40_cross_group_high_tensor_result.json').write_text(json.dumps(O,indent=2)+'\n');print({k:v for k,v in O.items()if k!='verified_physical_crop_constraints'},flush=True)
if __name__=='__main__':verify()
