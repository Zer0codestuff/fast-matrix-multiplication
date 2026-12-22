"""Constrained exact discovery on the 7×6×4 exceptional point.
C factors lie in the rank-one quadric or its exceptional diagonal secant."""
from pathlib import Path
import itertools as it,json,time,random
import numpy as np
from fractions import Fraction as Q
import sympy as sp
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1833_exceptional_near_pencil_wedge_restrictions import get
from fmm_a1835_exceptional_near_four_way_flattening import normal
from fmm_a1245_portal_jet_rank_cleanup import shorten,tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
def run(A,S,limit,j):
 U,V=get(A,S)
 F=shorten([[{i:Q(q)for i,q in a.items()if q}for a in x]for x in U+V if all(x)])
 assert len(F)==10
 T=tensor(F);I=marginal_pivots(T);a,b,c=list(map(len,I))
 C0=normal(F,j==0);MF=sp.Matrix.hstack(*(sp.Matrix(list(V))for V in C0));MI=MF.inv()
 E=np.array([[float(z)for z in R]for R in MF.tolist()]);D=np.zeros((a,b,4))
 for i,x in enumerate(I[0]):
    for k,y in enumerate(I[1]):
       D[i,k,:]=E@np.array([float(T.get((x,y,c),0))for c in range(4)])
 X=[np.array([[float(F[q][h].get(i,0))for q in range(10)]for i in I[h]])for h in range(2)]
 O=[E@np.array([float(F[q][2].get(i,0))for i in range(4)])for q in range(10)]
 L=[q for q in range(10)if abs(np.linalg.det(O[q].reshape(2,2)))>1e-10]
 assert len(L)==1;ell=L[0]
 rr=np.random.default_rng(1840+j);R=[];best=float('inf');n=9
 diag=np.array([[1.,0.],[0.,0.],[0.,0.],[0.,1.]])
 Y0=[D.transpose(g,(g+1)%3,(g+2)%3).reshape(D.shape[g],-1)for g in range(2)]
 for it0 in range(80):
    if time.monotonic()>limit:break
    drop=(it0+(-1 if it0>16 else 0))%10
    if drop==ell:continue
    ix=[q for q in range(10)if q!=drop]
    count=2+it0%3
    # Prefer converting the true native diagonal rank-one endpoints.
    cap=[q for q in ix if q!=ell and np.linalg.norm(O[q][[1,2]])<1e-12]
    rest=[q for q in ix if q!=ell and q not in cap];rr.shuffle(cap);rr.shuffle(rest)
    Y={ix.index(q)for q in ([ell]+(cap+rest)[:count-1])}
    L0=[r for r in range(n)if r in Y];Q0=[r for r in range(n)if r not in Y]
    B=[W[:,ix].copy()for W in X]
    noise=(.01,.04,.12,.25)[(it0//6)%4]
    B=[W+noise*(rr.normal(size=W.shape)+1j*rr.normal(size=W.shape)) for W in B]
    rows=np.zeros((n,2),dtype=complex);cols=np.zeros((n,2),dtype=complex);dd=np.zeros((n,2),dtype=complex)
    for k in L0:dd[k]=O[ix[k]][[0,3]]+.1*noise*rr.normal(size=2)
    for k in Q0:
       u,s,v=np.linalg.svd(O[ix[k]].reshape(2,2));rows[k]=u[:,0]*s[0]**.5+noise*rr.normal(size=2);cols[k]=v[0]*s[0]**.5+noise*rr.normal(size=2)
    T0=[]
    for i in range(1400):
       C=np.einsum('ir,is->irs',rows,cols).reshape(n,4).T
       C[:,L0]=diag@dd[L0].T
       for h in range(2):
          f=1-h
          Q1=np.einsum('ir,jr->ijr',B[f],C)if h==0 else np.einsum('ir,jr->ijr',C,B[f])
          P=Q1.reshape(-1,n)
          B[h]=np.linalg.lstsq(P,Y0[h].T,rcond=2e-13)[0].T
       G=np.einsum('ir,jr->ijr',*B).reshape(-1,n)
       for free in (0,1):
          W=np.zeros((n,4,2),dtype=complex)
          W[L0]=diag
          for p in Q0:
             W[p]=np.einsum('i,jk->ijk',rows[p],np.eye(2)).reshape(4,2) if free==1 else np.einsum('ik,j->ijk',np.eye(2),cols[p]).reshape(4,2)
          H=np.einsum('ir,rkj->ikrj',G,W).reshape(-1,2*n)
          coeff=np.linalg.lstsq(H,D.reshape(-1),rcond=2e-13)[0].reshape(n,2)
          dd[L0]=coeff[L0]
          if free==1:cols[Q0]=coeff[Q0]
          else:rows[Q0]=coeff[Q0]
       if i%10==0 or i==1399:
          C=np.einsum('ir,is->irs',rows,cols).reshape(n,4).T;C[:,L0]=diag@dd[L0].T
          e=float(np.linalg.norm(np.einsum('ir,jr,kr->ijk',B[0],B[1],C)-D))
          T0.append(e)
          if e<1e-10 or (len(T0)>20 and abs(e-T0[-14])<1e-12):break
       if i%50==0:
          for h in range(2):
             z=np.linalg.norm(B[h],axis=0).clip(1e-30);B[h]/=z
             rows[Q0]*=z[Q0,None];dd[L0]*=z[L0,None]
    R.append(dict(drop=drop,L=sorted(Y),residual=e,iterations=i))
    if e<best:
       best=e;print(A['exterior'],'C-constrained best',e,'L',len(Y),flush=True)
    if e>1e-7:continue
    for p in range(n):
       for h in range(2):
          z=B[h][np.argmax(abs(B[h][:,p])),p]
          if z:B[h][:,p]/=z;C[:,p]*=z
    for k in (8,16,64,256,1024,32768,10000000):
       Z=[]
       for p in range(n):
          X0=[{i:(sp.Rational(Q(float(v.real)).limit_denominator(k))+sp.I*sp.Rational(Q(float(v.imag)).limit_denominator(k)))for i,v in enumerate(B[h][:,p])if abs(v)>1e-9}for h in range(2)]
          U0=MI*sp.Matrix([(sp.Rational(Q(float(x.real)).limit_denominator(k))+sp.I*sp.Rational(Q(float(x.imag)).limit_denominator(k)))for x in C[:,p]])
          X0.append({i:sp.expand(z)for i,z in enumerate(U0)if z});Z.append(X0)
       D0={tuple(I[h].index(t) if h<2 else t for h,t in enumerate(X)):q for X,q in T.items()if X[0]in I[0]and X[1]in I[1]}
       ZZ={q:sp.expand(z)for q,z in tensor(Z).items()if sp.expand(z)}
       if ZZ==D0:
          print('VERIFIED EXCEPTIONAL NINE',A['exterior'],flush=True)
          return dict(verified=True,rank=9,trial=R,compact_formula=[[[[i,str(q)]for i,q in U.items()]for U in F]for F in Z])
 return dict(verified=False,trial=R)
def main():
 S,_,_,_=frame();E=json.loads(Path('FMM-A1820-triple-anchor-exact-triangle-lift-result.json').read_text());R=[]
 for j in (0,3):
    A=E[j];X=run(A,S,time.monotonic()+37,j);R.append(dict(E=A['exterior'],**X))
    if X['verified']:break
 with Path('FMM-A1843-exceptional-near-quadric-line-complex-search-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
