#!/usr/bin/env python3
"""Prove a rational third-character rank-profile arc, if low-degree Padé fits."""
from pathlib import Path
from itertools import product,combinations,permutations
from fractions import Fraction as Q
from math import lcm
import numpy as np,hashlib,json
from flint import fmpq_mat
from sympy import symbols,factor
from verify_D873_DPS48_full_tangent import mod
p=1009
def fit(S,d,e):
 rows=[];width=len(S[0])
 for a in range(e+1,len(S)):
  R=np.column_stack([S[a-k] if k<=a else np.zeros(width,np.int64) for k in range(d+1)])
  rows.extend([[int(x)for x in r]for r in R if np.any(r)])
 if not rows:return None
 C=np.array(rows,np.int64);B=np.column_stack((C[:,1:],-C[:,0]))
 r,n=mod(B.T%p,p).rref();ix=[next(j for j in range(len(B))if r[i,j])for i in range(n)]
 F,g=fmpq_mat(len(ix),d+1,B[ix].reshape(-1).tolist()).rref()
 k=[next(j for j in range(d+1)if F[i,j])for i in range(g)]
 if d in k:return None
 a=[Q(1)]+[Q(0)]*d
 for i,j in enumerate(k):a[j+1]=Q(str(F[i,d]))
 h=lcm(*(c.denominator for c in a));v=np.array([int(h*c)for c in a],object)
 if np.any(C.astype(object)@v):return None
 N=[]
 for i in range(e+1):
  N.append(sum(v[k]*S[i-k].astype(object)for k in range(min(i,d)+1)))
 return v,N
def prove(d,p):
 Z0=p[0].reshape(48,3,16)
 Q0=[P.reshape(48,3,16)for P in p]
 m0=4096;m1=3456;m2=768;T=np.einsum('ti,tj,tk->ijk',*Z0.transpose(1,0,2)).reshape(-1)
 y=3*max(len(d)-1,len(p)-1)+1;Z=[np.zeros(m0,np.int64)for i in range(y)]
 A=[np.zeros(m1,np.int64)for i in range(y)];B=[np.zeros(m2,np.int64)for i in range(y)]
 def setup(m):
  I=[];sg=[]
  for s in combinations(range(4),m):
   for t in combinations(range(4),m):
    for j in permutations(range(m)):
     I.append([4*s[k]+t[j[k]]for k in range(m)])
     sg.append((-1)**sum(j[a]>j[b]for a,b in combinations(range(m),2)))
  return np.array(I),np.array(sg)
 U,us=setup(2);V,vs=setup(3)
 mx=max(int(np.max(np.abs(w)))for w in p)
 b=mx**3*48*len(p)**3 + int(np.max(np.abs(d)))**3*len(d)**3*int(np.max(np.abs(T)))
 assert b<2**62
 for i,j,k in product(range(len(Q0)),repeat=3):
  a,b0,c=Q0[i],Q0[j],Q0[k]
  Z[i+j+k]+=np.einsum('ti,tj,tk->ijk',a[:,0],b0[:,1],c[:,2]).reshape(-1)
  P=a[32:].reshape(48,16)[:,V[:,0]]*b0[32:].reshape(48,16)[:,V[:,1]]*c[32:].reshape(48,16)[:,V[:,2]]*vs
  B[i+j+k]+=np.sum(P.reshape(48,16,6),axis=2).reshape(-1)
 for i,j in product(range(len(Q0)),repeat=2):
  a,b0=Q0[i],Q0[j]
  P=a[:32].reshape(96,16)[:,U[:,0]]*b0[:32].reshape(96,16)[:,U[:,1]]*us
  A[i+j]+=np.sum(P.reshape(96,36,2),axis=2).reshape(-1)
 for i,j,k in product(range(len(d)),repeat=3):
  Z[i+j+k]-=(int(d[i])*int(d[j])*int(d[k]))*(T//int(d[0])**3)
 if any(np.any(a)for a in Z+A+B):return None
 return y*(m0+m1+m2),b
if __name__=='__main__':
 P=Path('verify-D916-DPS48-third-character-jets.json')
 z=json.loads(P.read_bytes());T=[]
 for i,d,L in z['jets']:
  X=np.zeros(2304,np.int64)
  for j,v in L:q=Q(v,d);assert q.denominator==1;X[j]=int(q)
  T.append(X)
 for q in range(1,21):
  for d in range(q+1):
   e=q-d
   if max(d,e)>=len(T)-1:continue
   Y=fit(T,d,e)
   if Y is None:continue
   den,p=Y
   if max(max(map(abs,den)),int(np.max(np.abs(p))))>=2**60:continue
   den=np.array(den,np.int64);p=np.array(p,np.int64)
   L=prove(den,p)
   print('candidate',d,e,den.tolist(),'verified',L,flush=True)
   if L is None:continue
   x=symbols('x')
   out=dict(source_jet_sha=hashlib.sha256(P.read_bytes()).hexdigest(),ordinary_products=48,
        scale=[1,4,4],num=[[i,[(j,int(v))for j,v in enumerate(R)if v]]for i,R in enumerate(p)],
        den=den.tolist(),den_factored=str(factor(sum(int(c)*x**j for j,c in enumerate(den)))),exact_full_checks=L[0],exact_abs_bound=L[1])
   S=json.dumps(out,indent=2)+'\n';Path('verify-D917-DPS48-third-character-rational-arc.json').write_text(S)
   print(hashlib.sha256(S.encode()).hexdigest(),{k:v for k,v in out.items()if k!='num'},flush=True)
   raise SystemExit
 print('No candidate')
