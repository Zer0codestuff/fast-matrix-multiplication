#!/usr/bin/env python3
"""Compile the independent integral vertex tape on public small integer leaves."""
from itertools import product
from pathlib import Path
import numpy as np, json,hashlib,re,sys
from sympy import Matrix
def pair(W):
 N=Matrix(W.tolist())
 assert abs(N.det())==1 and abs((N-Matrix.eye(W.shape[0])).det())==1
 return np.array(N.inv().tolist(),np.int64),np.array((N-Matrix.eye(W.shape[0])).inv().tolist(),np.int64)
def main():
 P=Path('verify-D1069-DPS48-independent-vertex-integral-laurent.json')
 D=json.loads(P.read_text())
 m,n,p=map(int,sys.argv[1:4]);N0=[m,n,p]; A0,B0,C0=4*m,4*n,4*p
 X=np.array([[0,1],[1,1]],np.int64)
 J=np.array([[0,0,1],[1,0,1],[0,1,0]],np.int64)
 from scipy.linalg import block_diag
 T=[block_diag(*([X]*(x//2)if x%2==0 else [X]*((x-3)//2)+[J]))for x in N0]
 inv=list(map(pair,T))
 Z=[]
 for item in D['slot_factors']:
  L=[]
  for a,Y in enumerate(item):
   b=(a+1)%3
   F=np.zeros((4,4,len(T[a]),len(T[b]),len(T[a]),len(T[b])),np.int64) if a<2 else np.zeros((4,4,len(T[b]),len(T[a]),len(T[b]),len(T[a])),np.int64)
   def pm(j,k,d):
      return np.linalg.matrix_power(T[j],k) @ np.linalg.matrix_power(inv[j][0],d[2*j]) @ np.linalg.matrix_power(inv[j][1],d[2*j+1])
   for v,(e,c)in enumerate(Y):
    u,w=divmod(v,4)
    for k,z in c:
     assert k[(a+2)%3]==e[2*((a+2)%3)]==e[2*((a+2)%3)+1]==0
     f,g=pm(a,k[a],e),pm(b,k[b],e)
     if a<2:F[u,w]+=z*np.einsum('ir,sj->ijrs',f,g)
     else:F[w,u]+=z*np.einsum('ir,sj->ijrs',g,f)
   L.append(F)
  Z.append(L)
 Q=Path('../../../.local/ref/renew/solven.json');Data=json.loads(Q.read_text())['schemes']
 S=next(x for x in Data if x.get('file')==sys.argv[4])
 assert sorted(S['format'])==sorted(N0) and 'Z'in S['fields']
 assert S['format']==N0 and S.get('commutative') is not True
 r=S['rank']
 D0=[np.zeros((r,a,b),np.int64)for a,b in ((m,n),(n,p),(m,p))]
 def linear(v,f,pat):
  v=v.replace(' ','')
  d=re.findall(r'([+-]?)([0-9]*)([ab])([1-9])([1-9])',v)
  assert d and ''.join(''.join(x)for x in d)==v
  for s,a,k,i,j in d:assert k==pat;f[int(i)-1,int(j)-1]+=(-1 if s=='-'else 1)*(int(a)if a else 1)
 for t,line in enumerate(S['multiplications']):
  d=re.fullmatch(r'm([0-9]+) = \((.*)\)\s*\*\s*\((.*)\)',line)
  assert d and int(d[1])==t+1,line
  linear(d[2],D0[0][t],'a');linear(d[3],D0[1][t],'b')
 for line in S['elements']:
  d=re.fullmatch(r'c([1-9])([1-9]) = (.*)',line);assert d
  i,j=int(d[1])-1,int(d[2])-1;z=d[3].replace(' ','')
  terms=re.findall(r'([+-]?)([0-9]*)m([0-9]+)',z);assert ''.join(a+b+'m'+c for a,b,c in terms)==z
  for s,a,k in terms:D0[2][int(k)-1,i,j]+=(-1 if s=='-'else 1)*(int(a)if a else 1)
 A,B,C=D0
 K=np.einsum('tij,tkl,tpq->ijklpq',A,B,C);E=np.zeros_like(K)
 for i,j,k in product(range(m),range(n),range(p)):E[i,j,j,k,i,k]=1
 assert np.array_equal(K,E)
 F=[]
 for Ua,Vb,Wc in Z:
  A,B,C=D0
  U=np.einsum('tij,abijrs->tarbs',A,Ua).reshape(r,A0*B0)
  V=np.einsum('tij,abijrs->tarbs',B,Vb).reshape(r,B0*C0)
  W=np.einsum('trs,abijrs->taibj',C,Wc).reshape(r,A0*C0)
  F.append([U,V,W])
 U,V,W=[np.concatenate([x[a]for x in F])for a in range(3)]
 assert len(U)==48*r and all(np.any(T,axis=1).all()for T in (U,V,W))
 bound=sum(int(a)*int(b)*int(c) for a,b,c in zip(*(np.abs(T).max(axis=1)for T in (U,V,W))))
 assert bound<2**62
 H=np.einsum('ti,tj,tk->ijk',U,V,W).reshape(A0,B0,B0,C0,A0,C0);E=np.zeros_like(H)
 for i,j,k in product(range(A0),range(B0),range(C0)):E[i,j,j,k,i,k]=1
 assert np.array_equal(H,E),(np.count_nonzero(H-E),np.max(np.abs(H-E)))
 Y=dict(source_sha=hashlib.sha256(P.read_bytes()).hexdigest(),inner_source=S['file'],inner_rank=r,inner_recipe_sha256=hashlib.sha256(json.dumps([A.tolist()for A in D0]).encode()).hexdigest(),inner_recipe=[A.tolist()for A in D0],
    companions=[x.tolist()for x in T],output='ordinary row-major',rank_upper=48*r,all_brent_coefficients=int(H.size),
    all_exact=True,active_mod2=int(sum(np.any(U%2,axis=1)&np.any(V%2,axis=1)&np.any(W%2,axis=1))),
    max_abs_coefficient=max(int(np.abs(A).max())for A in (U,V,W)),term_factors=[A.tolist()for A in (U,V,W)])
 path=Path(f'verify-D1071-DPS48-all-ring-{A0}x{B0}x{C0}-rank{48*r}.json');s=json.dumps(Y,separators=(',',':'))+'\n';path.write_text(s)
 print(path,hashlib.sha256(s.encode()).hexdigest(),H.size,Y['active_mod2'],Y['max_abs_coefficient'])
if __name__=='__main__':main()
