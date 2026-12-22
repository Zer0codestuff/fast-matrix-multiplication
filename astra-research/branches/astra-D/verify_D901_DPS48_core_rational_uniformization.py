#!/usr/bin/env python3
"""Uniformize nodal projective U-curve; reconstruct and prove all 16 core factors."""
from pathlib import Path
from itertools import product,combinations,permutations
from fractions import Fraction as Q
import hashlib,json,numpy as np
from sympy import Matrix, symbols, factor
from flint import fmpq,fmpq_poly,fmpq_mat
from verify_D873_DPS48_full_tangent import raw

def q(a):return fmpq(str(a)) if isinstance(a,str) else fmpq(a)
def compose(S,x,n):
 z=fmpq_poly()
 for c in reversed(S.coeffs()):z=(z*x+c).truncate(n)
 return z
def reversion(S,n):
 assert not S[0] and S[1]
 U=fmpq_poly([0,1/S[1]])
 for k in range(2,n):
  v=compose(S,U,k+1)[k]
  U-=fmpq_poly([0]*k+[v/S[1]])
 assert compose(S,U,n)==fmpq_poly([0,1])
 return U
def fit(X,d,e):
 N=len(X[0])
 rows=[]
 for k in range(e+1,N):
  for S in X:
   v=[S[k-j]if k>=j else q(0) for j in range(1,d+1)]+[-S[k]]
   if any(v):rows.append(v)
 if d:
  B,n=fmpq_mat(len(rows),d+1,[v for r in rows for v in r]).rref()
  J=[next(k for k in range(d+1)if B[j,k])for j in range(n)]
  if d in J:return None
  A=[q(1)]+[q(0)]*d
  for i,j in enumerate(J):A[j+1]=B[i,d]
 else:
  if any(any(r)for r in rows):return None
  A=[q(1)]
 D=fmpq_poly(A)
 S=[(D*fmpq_poly(v)).truncate(e+1)for v in X]
 if any((D*fmpq_poly(v)-u).truncate(N)for u,v in zip(S,X)):return None
 return D,S

def main():
 P=Path('verify-D896-fixed-rank-two-core-jets.json')
 J=Path('scout-D899-DPS48-full-core-symmetry.json')
 z=json.loads(P.read_bytes());T=json.loads(J.read_bytes())
 N=len(z['jets']);V=[[q(0)]*N for k in range(48)]
 for n,d,L in z['jets']:
  for k,v in L:
   if k<48:V[k][n]=fmpq(v,d)
 # Take p = U_32[0,2] / (U_32[0,3]-1), the slope through the node.
 U=fmpq_poly(V[2]);H=fmpq_poly(V[3])-1
 inv=[1/H[0]]
 for i in range(1,N):inv.append(-sum(H[j]*inv[i-j]for j in range(1,i+1))/H[0])
 H0=(U*fmpq_poly(inv)).truncate(N);O=reversion(H0,N)
 S=[compose(fmpq_poly(v),O,N)for v in V]
 H=[[]for _ in range(3)]
 for a in range(3):
  X=[[s[i]for i in range(N)]for s in S[16*a:16*a+16]]
  done=False
  for m in range(1,2*(N-3)):
   for d in range(m+1):
    e=m-d
    if max(d,e)>=N-2:continue
    M=fit(X,d,e)
    if M is None:continue
    print(a,d,e,str(M[0]),flush=True)
    H[a]=M;done=True;break
   if done:break
  if not done:break
 if not all(H):
  print('missing rational representative');return
 Base,sc,_=raw();base=Base[32:].reshape(16,3,4,4)
 # Geometry only uses characteristic zero. All source pin matrices are exact.
 Gs=[]
 for h in T['subgroup_matrices']:
  G=[Matrix(4,4,r)for r in h['gauges']]
  Gs.append((h['permutation'],h['axes'],h['reflect'],G,[A.inv()for A in G],[[q(x)for x in r]for r in h['scales']]))
 Y={};tags={}
 for j,a in product(range(16),range(3)):
  g,k=next((g,k)for g in Gs for k in range(3)if g[0][0]==j and g[1][a]==k)
  _,axes,ref,X,Xi,rat=g;D,S=H[k]
  A=np.empty(16,dtype=object)
  for t,w in enumerate(S):A[t]=w
  A=A.reshape(4,4)
  B=np.array([q(str(u))for u in X[a]],dtype=object).reshape(4,4)
  C=np.array([q(str(u))for u in Xi[(a+1)%3]],dtype=object).reshape(4,4)
  Y[j,a]=B@(A.T if ref else A)@C*fmpq(sc[a],sc[k])/rat[0][a]
  tags[j,a]=D
  assert [q(v[0]/D[0]) for v in Y[j,a].flat]==[q(int(v))for v in base[j,a].flat]
 def det3(A):
  return sum((-1)**sum(p[i]>p[j]for i,j in combinations(range(3),2))*A[0,p[0]]*A[1,p[1]]*A[2,p[2]]for p in permutations(range(3)))
 n0=0
 for A in Y.values():
  for i in combinations(range(4),3):
   for j in combinations(range(4),3):
    assert not det3(A[np.ix_(i,j)])
    n0+=1
 d=H[0][0]*H[1][0]*H[2][0]
 assert all(tags[i,0]*tags[i,1]*tags[i,2]==d for i in range(16))
 ref=np.einsum('ti,tj,tk->ijk',*base.reshape(16,3,16).transpose(1,0,2))
 for k,l,m in product(range(16),repeat=3):
  C=sum(Y[i,0].reshape(-1)[k]*Y[i,1].reshape(-1)[l]*Y[i,2].reshape(-1)[m]for i in range(16))
  assert C==d*int(ref[k,l,m])
 def serial(poly):return list(map(str,poly.coeffs()))
 doc=dict(jet_pin=hashlib.sha256(P.read_bytes()).hexdigest(),symmetry_pin=hashlib.sha256(J.read_bytes()).hexdigest(),
   parameter='t = U32[0,2] / (U32[0,3]-1)',ordinary_terms=48,unchanged_slots=list(range(32)),
   factor_rank_at_most=2,exact_rank_minor_identities=n0,exact_brent_polynomials=4096,
   exact_brent_degree_bound=d.degree(),representatives=[dict(denominator=serial(D),numerators=list(map(serial,S)))for D,S in H],
   factors=[dict(slot=32+i,axis=a,denominator=serial(tags[i,a]),numerators=[serial(p)for p in Y[i,a].flat])for i,a in sorted(Y)])
 st=json.dumps(doc,indent=2)+'\n';Path('verify-D901-DPS48-core-rational-uniformization.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(), {k:v for k,v in doc.items()if k not in ('factors','representatives','unchanged_slots')})
if __name__=='__main__':main()
