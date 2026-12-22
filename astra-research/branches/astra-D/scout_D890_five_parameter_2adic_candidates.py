#!/usr/bin/env python3
"""Try integral trace constraints on both shaped vertex moduli before lattice search."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product,combinations
from math import lcm,gcd
from collections import Counter
import json,numpy as np
from verify_D823_DPS48_stochastic_rounding_variance import load

def strip(A,q):
 g=gcd(q,*(int(v)for v in A.flat))
 return A//g,q//g
def v2(k):
 k=abs(int(k))
 return (k&-k).bit_length()-1 if k else 1000
def eval(A,Z,x,y):
 d=sum(c*x**b*y**c0 for (b,c0),c in Z)*A['scale']
 if not d:return
 fa=[(x**a*y**b,S)for (a,b),S in A['L_channels']]
 fb=[(x**a*y**b,S)for (a,b),S in A['R_channels']]
 u=lcm(*(Q(c/d).denominator for c,_ in fa+fb))
 M=[]
 for F in (fa,fb):
  B=np.zeros(256,dtype=object)
  for c,S in F:
   w=int(c*u/d)
   for i,v in S:B[i]+=w*v
  M.append(B.reshape(64,4))
 return M,u
def main():
 P=Path('verify-D887-DPS48-five-parameter-splice.json');z=json.loads(P.read_bytes())
 D=z['denominators'];A=z['local_vertex_tapes'];R=z['channels_per_slot'];B=np.cumsum([0]+R);X=[]
 ns=(-4,-3,-2,-1,2,3,4,5)
 palette=[]
 for i in [0,2]:
  S=[]
  for a,c in product(ns,repeat=2):
   b=Q(a*(1-c),c)
   x=a+b-1;y=(b-a)/2
   X=eval(A[i],D[i],x,y)
   if X is not None:S.append((a,c,X[0],X[1]))
  palette.append(S)
 Ts=[Q(h)for h in (0,-2,1,-3,2,-4,-1)if h!=-1]
 C={}
 for t in Ts:
  X=eval(A[1],D[1],t,Q(0))
  if X is not None:C[t]=X
 T0=np.array(load(),dtype=object).reshape(48,3,4,4)
 base=[]
 for J,L in combinations(range(48),2):
  for g in range(3):
   a=[J]*3;b=[L]*3;a[g]=L;b[g]=J
   base.append([a,b])
 # Two-slot trace-pair calculation only: each unordered pair and singleton differing mode.
 a0=np.array([v[0]for v in base],np.int64).T
 a1=np.array([v[1]for v in base],np.int64).T
 best=10**10;out=[];nr=0
 for a,c,L,q in palette[0]:
  for s,t,H,d in palette[1]:
   for w,(M,g) in C.items():
    J=[L,M,H];ss=[q,g,d]
    Vqs=[ss[k]*ss[(k+1)%3]for k in range(3)]
    # Reduce each leg globally before mod arithmetic, particularly at even parameter poles.
    V=[]
    for i in range(3):
     v=np.array([J[i][0][B[t]:B[t+1]].T@J[(i+1)%3][1][B[t]:B[t+1]] for t in range(48)],dtype=object)
     v,m=strip(v,Vqs[i]);V.append(v);Vqs[i]=m
    v=v2(Vqs[0]*Vqs[1]*Vqs[2]);nr+=1
    if 2*v>=30:continue
    mod=1<<max(2*v,1)
    if v:
     u,j,k=np.array([np.array(a%mod,np.int64)for a in V])
     T=np.einsum('aij,ajk,aki->a',u[a0[0]],j[a0[1]],k[a0[2]])%mod
     U=np.einsum('aij,ajk,aki->a',u[a1[0]],j[a1[1]],k[a1[2]])%mod
     bad=np.count_nonzero(T*U%mod)
    else:bad=0
    if bad<best:
     best=bad;print(nr,'best',best,(a,c,s,t,str(w)),Vqs,'sumv',v,flush=True)
     out=[]
    if bad==best:out.append([a,c,s,t,str(w),Vqs,int(bad)])
 doc=dict(rows=nr,best=best,winners=out)
 st=json.dumps(doc,indent=2)+'\n';Path('scout-D890-five-parameter-2adic-candidates.json').write_text(st)
 print('done',nr,'best',best,'winners',len(out),flush=True)
if __name__=='__main__':main()
