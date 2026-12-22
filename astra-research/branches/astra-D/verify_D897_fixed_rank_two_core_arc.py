#!/usr/bin/env python3
"""Try to reconstruct and prove an exact rational fixed-32 core arc from its jets."""
from itertools import combinations,permutations,product
from pathlib import Path
from math import lcm,gcd
from fractions import Fraction as Q
import hashlib,json,numpy as np
from flint import fmpq_mat
from verify_D873_DPS48_full_tangent import mod
from sympy import symbols, factor

def fit(S,d,e):
    # S is in the rescaling t=8u, with integral coefficients.
    rows=[]
    for a in range(e+1,len(S)):
      R=np.column_stack([S[a-k] if k<=a else np.zeros(768,np.int64) for k in range(d+1)])
      rows.extend([[int(x)for x in r]for r in R if np.any(r)])
    if not rows:return None
    C=np.array(rows,np.int64);B=np.column_stack((C[:,1:],-C[:,0]))
    r,n=mod(B.T%1009,1009).rref();ix=[next(j for j in range(len(B))if r[i,j])for i in range(n)]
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
    x=0
    F0=p[0].reshape(16,3,16)
    M=np.einsum('ti,tj,tk->ijk',*F0.transpose(1,0,2)).reshape(-1)
    Q0=[P.reshape(16,3,16)for P in p]
    Z=[np.zeros(4096,np.int64)for i in range(3*max(len(d),len(p))+1)]
    H=[np.zeros((48,16),np.int64)for i in range(len(Z))]
    IX=[];sg=[]
    for s in combinations(range(4),3):
      for t in combinations(range(4),3):
        for j in permutations(range(3)):
          i=s[0]*4+t[j[0]];k=s[1]*4+t[j[1]];l=s[2]*4+t[j[2]]
          IX.append((i,k,l));sg.append((-1)**sum(j[a]>j[b]for a,b in combinations(range(3),2)))
    I=np.array(IX,np.intp);sg=np.array(sg,np.int64)
    def mx(T):return max(int(np.max(np.abs(w)))for w in T)
    bound1=len(p)**3*16*mx(p)**3
    d3=len(d)**3*mx(d)**3*int(np.max(np.abs(M)))
    assert bound1+d3<2**62
    for i,j,k in product(range(len(Q0)),repeat=3):
      a,b,c=Q0[i],Q0[j],Q0[k]
      Z[i+j+k]+=np.einsum('ti,tj,tk->ijk',a[:,0],b[:,1],c[:,2]).reshape(-1)
      P=a.reshape(48,16)[:,I[:,0]]*b.reshape(48,16)[:,I[:,1]]*c.reshape(48,16)[:,I[:,2]]*sg
      H[i+j+k]+=np.sum(P.reshape(48,16,6),axis=2)
    assert d[0]!=0
    # M has already been computed from the scaled constant numerators.
    for i,j,k in product(range(len(d)),repeat=3):
      Z[i+j+k]-=(int(d[i])*int(d[j])*int(d[k]))*(M//int(d[0])**3)
    if any(np.any(a)for a in Z+H):return None
    return (4096+768)*(3*max(len(d)-1,len(p)-1)+1),bound1+d3
if __name__=='__main__':
 P=Path('verify-D896-fixed-rank-two-core-jets.json')
 z=json.loads(P.read_bytes());T=[]
 for i,d,L in z['jets']:
  X=np.zeros(768,np.int64)
  for j,v in L:q=Q(v*(8**i),d);assert q.denominator==1;X[j]=int(q)
  T.append(X)
 for q in range(1,18):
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
   out=dict(source_jet_sha=hashlib.sha256(P.read_bytes()).hexdigest(),rank_two_cores=list(range(32,48)),
        scale=[1,4,4],num=[[i,[(j,int(v))for j,v in enumerate(R)if v]]for i,R in enumerate(p)],
        den=den.tolist(),den_factored=str(factor(sum(int(c)*x**j for j,c in enumerate(den)))),exact_full_checks=L[0],exact_abs_bound=L[1])
   S=json.dumps(out,indent=2)+'\n';Path('verify-D897-fixed-rank-two-core-rational-arc.json').write_text(S)
   print(hashlib.sha256(S.encode()).hexdigest(),{k:v for k,v in out.items()if k!='num'},flush=True)
   raise SystemExit
 print('No candidate')
