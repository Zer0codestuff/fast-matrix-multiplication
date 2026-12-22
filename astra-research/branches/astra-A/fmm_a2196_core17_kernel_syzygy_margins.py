#!/usr/bin/env python3
"""Replay polynomial kernels of the actual, isolated 6³/153 subtotal."""
from pathlib import Path
from itertools import product
from fractions import Fraction
import json
import sympy as S
from fmm_a1992_KW_rank153_F2_mod4_audit import rank

def data():
 J=next(x for x in json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'))if x['k']==17)
 p=S.symbols('p0:10')
 p0,p1,p2,p3,p4,p5,p6,p7,p8,p9=p;s=p0+p1-p2;h=s+p8-p9;t=p3+p5;l=t-p6
 R=[0]*12;L=[0]*12
 R[0]=-s*p1*p3*h;R[1]=-p2*p0*p3*h;R[2]=p0*p1*p3*h;R[3]=s*p0*p1*h;R[11]=p9*(p3+s)*p0*p1
 L[4]=t*(p5-p6)*l;L[6]=t*(p4+p6)*l;L[7]=-L[6];L[8]=-p4*t*(p5-p6);L[11]=p5*(p4+p6)*l
 A=[tuple(tuple(S.Rational(x)for x in q)for q in t)for t in J['terms']]
 return p,A,L,R

def measure(p,C,F,axis,field):
 pos=[i for i,f in enumerate(F)if f];F0=[f for f in F if f]
 H=[]
 for A in C:
  f=S.Poly(sum(A[axis][i]*F[i]for i in pos),*p,modulus=2) if field==2 else S.Poly(sum(A[axis][i]*F[i]for i in pos),*p)
  l=S.Poly(sum(a*b for a,b in zip(A[1],p)),*p,modulus=2) if field==2 else S.Poly(sum(a*b for a,b in zip(A[1],p)),*p)
  H.append((f*l).as_dict())
 K=sorted({m for f in H for m in f})
 J=[[int(f.get(m,0))for m in K]for f in H]
 return S.Matrix(J).rank() if field!=2 else rank(sum((v%2)<<i for i,v in enumerate(r))for r in J)

def main():
 p,A,L,R=data();M=S.zeros(12)
 for U,V,W in A:
    a=sum(x*y for x,y in zip(V,p))
    for j,k in product(range(12),repeat=2):
       if U[j] and W[k]: M[j,k]+=a*U[j]*W[k]
 assert all(S.expand(x)==0 for x in M*S.Matrix(R))
 assert all(S.expand(x)==0 for x in M.T*S.Matrix(L))
 q=[2,3,7,5,11,13,17,19,23,29];v=M.subs(dict(zip(p,q)))
 va=v.tolist()
 k=rank(sum((int(w)&1)<<i for i,w in enumerate(r))for r in va)
 from collections import Counter
 C0=Counter(Path('FMM-A2191-scan1-normal-rank.bin').read_bytes());assert max(C0)==11
 A0=[list(M.applyfunc(lambda x:int(x.coeff(j))%2).tolist())for j in p]
 from fmm_a2193_independent_rank_cut_replay import M as Ftab,rk
 v0=Path('FMM-A2191-scan1-normal-rank.bin').read_bytes()
 vals=((x,y)for x in range(1,1024)for y in range(x+1,1024)if y<(x^y))
 a,b=next((x,y)for (x,y),w in zip(vals,v0)if w==11)
 A1=[[[sum(A0[j][i][k]*(c>>j&1)for j in range(10))%2 for k in range(12)]for i in range(12)]for c in (a,b)]
 t=next(t for t in range(16)if rk([[x^Ftab[t][y]for x,y in zip(u,v)]for u,v in zip(*A1)],16)==11)
 q2=(a,b,t)
 Rg=S.gcd_list(R);Lg=S.gcd_list(L);assert Rg==Lg==1
 print('generic rational witness',q,v.rank(),'F2 witness',q2,flush=True)
 O={'R':[str(S.factor(x))for x in R],'L':[str(S.factor(x))for x in L],'Q_rank_witness':q,'F2_rank_witness':q2,'native':[{axis:measure(p,A,F,i,field)for axis,F,i in [('left',L,0),('right',R,2)]}for field in (0,2)]}
 print(O,flush=True)
 Path('FMM-A2196-core17-polynomial-kernel-margins-result.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
