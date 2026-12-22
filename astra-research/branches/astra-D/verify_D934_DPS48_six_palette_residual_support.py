#!/usr/bin/env python3
"""Prove exactly the (8,8,8) residual support bound for six independent palettes."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import hashlib,json,numpy as np
from sympy import Matrix
from flint import fmpq,fmpq_poly,fmpq_mpoly_ctx,fmpq_mat,nmod_mat
from audit_D876_LiWangHu_accurate_orbit_match import findmaps,read
R=fmpq_mpoly_ctx.get(('x','y'),'lex');x,y=R.gens();zero=R.constant(0)
S=fmpq_mpoly_ctx.get(('a','b','c','d'),'lex')
p=1009
def arr(X):return np.array([fmpq(str(v))for v in X],object).reshape(X.shape)
def normalized(X):
 s=next(v for v in X if v)
 return tuple(v/s for v in X)
def match_rays(X,Y):
 Q={normalized(q):i for i,q in enumerate(Y)}
 return [Q[normalized(v)]for v in X]
def ray(A,col):
 if col:A=A.T
 a=next(i for i,row in enumerate(A)if any(v[0,0]for v in row))
 return A[a]
def extend(A):
 a=A.numerator() if False else A
 return a
def make_poly(P):
 Z=json.loads(Path(P).read_bytes());K=np.empty(1536,object)
 for i in range(len(K)):K[i]=R.constant(0)
 for (a,b),L in Z['numerator']:
  g=x**a*y**b
  for i,q in L:K[i]+=q*g
 return K.reshape(48,2,4,4),Z['working_order']
def ms(q):
 a=fmpq(q);return int(a.numerator)*pow(int(a.denominator),-1,p)%p
def main():
 P=['verify-D881-DPS48-fixed-U-rational-surface.json','verify-D883-DPS48-fixed-V-explicit-rational-surface.json']
 A,aa=make_poly(P[0]);B,bb=make_poly(P[1])
 C=[([(ray(B[i,bb.index(0)],True),ray(B[i,bb.index(2)],False))for i in range(32)]),
    None,([(ray(A[i,aa.index(2)],True),ray(A[i,aa.index(1)],False))for i in range(32)])]
 _,T=read()
 G=findmaps(T[2],T[1],T[1],T[0])[0][2]
 H=G.inv()
 def coeff(V):return tuple(q[0,0]for q in V)
 Y0=[coeff(u)for u,v in C[2]];Y1=[coeff(v)for u,v in C[2]]
 R0=[normalized(tuple(next(B[:,k]for k in range(4)if any(B[:,k]))))for B in T[1,:32]]
 R1=[normalized(tuple(next(v for v in B if any(v))))for B in T[0,:32]]
 I0=match_rays([tuple(arr(H)@np.array([fmpq(str(v))for v in X],object))for X in R0],Y0)
 I1=match_rays([tuple(np.array([fmpq(str(v))for v in X],object)@arr(G))for X in R1],Y1)
 C[1]=[(arr(G)@C[2][a][0],C[2][b][1]@arr(H))for a,b in zip(I0,I1)]
 A0=[];B0=[];Den=[]
 for a in range(3):
  d=R.constant(1);N=[]
  for u,v in C[a]:
   G0=np.outer(u,v).reshape(-1);e=sum(u*v);assert e[0,0]
   g=e
   for f in G0:g=g.gcd(f)
   e=e//g;Q0=[v//g for v in G0]
   if e[0,0]!=1:
    q=e[0,0];e=e*(1/q);Q0=[u*(1/q)for u in Q0]
   N.append((e,Q0));d=(d*e)//d.gcd(e)
  Den.append(d)
  Y=np.empty((33,16),object)
  Y[0]=[d*int(i%5==0)for i in range(16)]
  for i,(e,L) in enumerate(N,1):
   q=d//e
   for j,f in enumerate(L):Y[i,j]=q*f
  A0.append(Y)
  I=sorted(set().union(*(set(f.to_dict())for f in Y.flat)))
  C0=[[Y[i,j][k]for i in range(33)]for k in I for j in range(16)]
  H,r=fmpq_mat(len(C0),33,[c for q in C0 for c in q]).rref();assert r==25
  B0.append([[H[i,j]for j in range(33)]for i in range(r)])
  print('vertex',a,'rank',r,'width',len(I),'den',d,flush=True)
 O=[]
 for a in range(3):
  b=(a+1)%3;c=(a+2)%3
  U=[[S.from_dict({(*k,0,0):v for k,v in f.to_dict().items()})for f in r]for r in A0[a]]
  V=[[S.from_dict({(0,0,*k):v for k,v in f.to_dict().items()})for f in r]for r in A0[b]]
  G=[[[[U[h][4*i+j]*V[h][4*k+l]*(-1 if h else 1)for h in range(33)]for l in range(4)]for k in range(4)]for i in range(4)for j in range(4)]
  M=[]
  for i,l in product(range(4),repeat=2):
   m=[]
   for j,k,h in product(range(4),range(4),range(25)):
    C0=G[4*i+j][k][l];B=B0[c][h]
    A=sum(v*w for v,w in zip(C0,B)if w and v)
    if not A:A=S.constant(0)
    m.append(A)
   M.append(m)
  X=np.array([[ms(A[0,0,0,0])for A in m]for m in M],np.int64)
  K,n=nmod_mat(*X.shape,X.reshape(-1).tolist(),p).rref();assert n==8
  u=[next(j for j in range(400)if K[i,j])for i in range(n)]
  D1=X[:,u].T;K,r=nmod_mat(*D1.shape,D1.reshape(-1).tolist(),p).rref();assert n==8
  v=[next(j for j in range(16)if K[i,j])for i in range(r)]
  ix=v+[j for j in range(16)if j not in set(v)]
  iy=u+[j for j in range(400)if j not in set(u)]
  M=[[M[i][j]for j in iy]for i in ix]
  pre=S.constant(1)
  for i in range(8):
   if not M[i][i][0,0,0,0]:
    j=next(j for j in range(i+1,8)if M[j][i][0,0,0,0]);M[i],M[j]=M[j],M[i]
   a0=M[i][i]
   assert a0 and a0[0,0,0,0]
   for j in range(i+1,16):
    t=M[j][i]
    for k in range(i+1,400):
     u0=a0*M[j][k]-t*M[i][k]
     if pre!=1:
      q,r=divmod(u0,pre);assert not r;u0=q
     M[j][k]=u0
    M[j][i]=S.constant(0)
   pre=a0
   print('axis',a,'pivot',i,'monomials',len(pre),flush=True)
  assert all(not f for r in M[8:]for f in r[8:])
  O.append(dict(axis=a,row_index=ix,column_index=iy[:8],minor_monomials=len(pre),all_Schur_complement_entries_zero=8*392))
 doc=dict(source_pins=[(q,hashlib.sha256(Path(q).read_bytes()).hexdigest())for q in P],
   middle_vertex_palette_map=[str(x)for x in G],middle_paired_representatives=[I0,I1],
   local_exact_projector_span_ranks=[25,25,25],independent_palette_variables=6,residual_mode_supports=O)
 st=json.dumps(doc,indent=2)+'\n';Path('verify-D934-DPS48-six-palette-residual-support.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),O)
if __name__=='__main__':main()
