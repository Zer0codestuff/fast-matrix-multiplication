#!/usr/bin/env python3
"""Prove a third-character rank-preserving arc by solving the 8 unknown W coefficients."""
from pathlib import Path
from itertools import product,combinations,permutations
from fractions import Fraction as Q
from math import lcm
import numpy as np,hashlib,json
from sympy import Matrix
from flint import fmpz_poly,fmpq_poly,fmpq,nmod_mat
from verify_D873_DPS48_full_tangent import raw
from verify_D858_fixed_output_dps_arc import det

def main():
 P=Path('scout-D921-third-character-conic-rational-representatives.json')
 K=Path('scout-D915-DPS48-third-character-slice.json')
 J=Path('verify-D916-DPS48-third-character-jets.json')
 z=json.loads(P.read_bytes());w=json.loads(K.read_bytes());j=json.loads(J.read_bytes())
 N=np.zeros((w['variables'],2304),np.int64)
 for k,L in enumerate(w['full_ambient_tangent_basis']):
  for i,q in L:N[k,i]=q
 P0=np.zeros((len(j['jets']),2304),np.int64)
 for k,d,L in j['jets']:
  for i,v in L:P0[k,i]=v
 Base,sc,_=raw();T=Base.reshape(48,3,4,4);VT=np.einsum('ti,tj,tk->ijk',*Base.transpose(1,0,2)).reshape(-1)
 U=np.empty((48,3,16),dtype=object);D0=[[None]*3 for _ in range(48)]
 Pf=[[None]*3 for _ in range(48)]
 denoms=[]
 for Q0,O in zip(z,w['orbits']):
  i,a=O[0];assert Q0['rep']==[i,a]
  idx=48*i+16*a
  B0=N[np.any(N[:,idx:idx+16],axis=1)]
  B=Matrix(B0[:,idx:idx+16]);R,ix=B.rref();assert len(ix)==len(B0)
  BM=B[:,list(ix)].inv()
  def expand(vec):
   assert len(vec)==16
   f=vec[list(ix)]@np.array([fmpq(str(v))for v in BM],object).reshape(BM.shape)
   assert all(x==y for x,y in zip(f@np.array(B.tolist(),np.int64).astype(object),vec))
   return f@B0.astype(object)
  missing=i>=32 and a==2
  if missing:
   S,v=Matrix(P0[:,idx:idx+16]).rref();assert len(v)==4
   Q0=np.array([[fmpq(str(c))for c in row]for row in S[:4,:].tolist()],dtype=object)
   V=[expand(row)for row in Q0]
   for k,b in O:Pf[k][b]=np.array([f[48*k+16*b:48*k+16*b+16]for f in V],object)
  else:
   Q0=np.empty(16,dtype=object)
   for k,L in enumerate(z[w['orbits'].index(O)]['num']):Q0[k]=fmpq_poly(list(map(fmpq,L)))
   D=fmpq_poly(list(map(fmpq,z[w['orbits'].index(O)]['den'])))
   V=expand(Q0);denoms.append(D)
   for k,b in O:
    D0[k][b]=D;U[k,b]=V[48*k+16*b:48*k+16*b+16]
    assert all(v[0]/D[0]==int(e)for v,e in zip(U[k,b],T[k,b].flat))
 D=fmpq_poly([1])
 for d in denoms:D=(D*d)//D.gcd(d)
 print('known common denom degree',D.degree(),flush=True)
 V=np.empty_like(U)
 for i,a in product(range(48),range(3)):
  if D0[i][a] is not None:
   q=D//D0[i][a]
   for j,h in enumerate(U[i,a]):V[i,a,j]=h*q
 B=np.full((4096,8),None,dtype=object)
 R=np.full(4096,None,dtype=object)
 for k,x in enumerate(VT):R[k]=D**3*int(x)
 for i in range(48):
  u,v=V[i,:2];known=Pf[i][2] is None
  if not known:
   rr=next(k for k,O in enumerate(w['orbits'][-4:])if [i,2] in O)
   t0=0 if rr==1 else 4
   assert rr in (1,3)
  for a,b in product(range(16),repeat=2):
   c=u[a]*v[b]
   if not c:continue
   j=256*a+16*b
   if known:
    for k,d in enumerate(V[i,2]):
     if d:R[j+k]-=c*d
   else:
    c=c*D
    for r in range(4):
     for k,h in enumerate(Pf[i][2][r]):
      if h:
       if B[j+k,t0+r] is None:B[j+k,t0+r]=c*h
       else:B[j+k,t0+r]+=c*h
 for a,b in zip(*np.where(B==None)):B[a,b]=fmpq_poly()
 prime=1009
 def F(a,p):return int(a.numerator)*pow(int(a.denominator),-1,p)%p
 K=np.array([F(v[0],prime)for v in B.flat],np.int64).reshape(4096,8).T
 X,r=nmod_mat(8,4096,K.reshape(-1).tolist(),prime).rref();assert r==8
 Ix=[next(j for j in range(4096)if X[i,j])for i in range(r)]
 C=[]
 for i in Ix:
  A=list(B[i])+[R[i]];g=lcm(*(int(f.denom())for f in A))
  C.append([(f*g).numer()for f in A])
 M=[a[:8]for a in C];sd=det(M);assert sd and sd[0]
 y=[]
 for k in range(8):
  Q0=[a[:k]+[c[8]]+a[k+1:]for a,c in zip(M,C)]
  n=det(Q0);q=n.gcd(sd);y.append((fmpq_poly(n//q),fmpq_poly(sd//q)))
 E=fmpq_poly([1])
 for a,b in y:E=(E*b)//E.gcd(b)
 P1=[n*(E//b)for n,b in y]
 print('missing W denominator degree',E.degree(),flush=True)
 for h,l in zip(B,R):
  assert sum(u*v for u,v in zip(h,P1))==l*E
 for i in range(32,48):
  rr=next(k for k,O in enumerate(w['orbits'][-4:])if [i,2] in O)
  t0=0 if rr==1 else 4
  for k in range(16):
   U[i,2,k]=sum(P1[t0+r]*Pf[i][2][r,k]for r in range(4))
  D0[i][2]=E
  assert [h[0]/E[0]for h in U[i,2]]==[int(e)for e in T[i,2].flat]
 def det3(A):
  return sum((-1)**sum(p[i]>p[j]for i,j in combinations(range(len(p)),2))*prod([A[k,p[k]]for k in range(len(p))])for p in permutations(range(A.shape[0])))
 def prod(L):
  r=1
  for v in L:r*=v
  return r
 count=0
 for i,a in product(range(48),range(3)):
  X=U[i,a].reshape(4,4);s=2+(i>=32)
  for j in combinations(range(4),s):
   for k in combinations(range(4),s):
    assert not det3(X[np.ix_(j,k)])
    count+=1
 def ser(x):return list(map(str,x.coeffs()))
 doc=dict(scout_sha=hashlib.sha256(P.read_bytes()).hexdigest(),slice_sha=hashlib.sha256(Path('scout-D915-DPS48-third-character-slice.json').read_bytes()).hexdigest(),
   source_jet_sha=hashlib.sha256(J.read_bytes()).hexdigest(),ordinary_terms=48,rank_profile_unchanged=True,
   known_factor_common_denom=ser(D),new_W_common_denom=ser(E),exact_Brent_polynomials=4096,exact_rank_minor_polynomials=count,
   factors=[dict(slot=i,axis=a,den=ser(D0[i][a]),num=[ser(h)for h in U[i,a]])for i,a in product(range(48),range(3))])
 st=json.dumps(doc,indent=2)+'\n';Path('verify-D922-DPS48-missing-profile-arc.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),{k:v for k,v in doc.items()if k!='factors'},flush=True)
if __name__=='__main__':main()
