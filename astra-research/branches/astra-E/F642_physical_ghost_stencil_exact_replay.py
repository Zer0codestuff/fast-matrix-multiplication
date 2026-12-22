#!/usr/bin/env python3
from pathlib import Path
from itertools import product
from random import Random
import json
P=Path(__file__).parent
mk=(0,2,3)
def phase(s):return(s>>8,s>>4&15,s&15)
def live(i,j,m,p,d):
 prev=None
 for t in range(m-1,-1,-1):
  a=2*(i>>t&1)+(j>>t&1)
  if prev is None and not(p>>a&1):return False
  if prev==a==d:return False
  prev=a
 return True
def mat(A,B,m,R,out,ctl):
 n=2**m;h=n//2
 C=[[0]*n for _ in range(n)]
 x,y,z=(ctl>>2,ctl>>1&1,ctl&1)
 K=[[i^(c*((i>>(m-2))&1)<<(m-1))for i in range(n)]for c in (x,y,z)]
 def block(F,a,b):return [[F[K[a][i]][K[b][j]] for j in range(n)]for i in range(n)]
 X,Y=block(A,0,1),block(B,1,2)
 for masks,child in R:
  ps=phase(child)
  V=[[ [sum(F[h*(k//2)+i][h*(k%2)+j]for k in range(4)if masks[g]>>k&1)
         for j in range(h)]for i in range(h)]for g,F in enumerate((X,Y))]
  for g in range(2):
   for i,j in product(range(h),repeat=2):
    if V[g][i][j]:assert live(i,j,m-1,ps[g],mk[g])
  Z=[[sum(V[0][i][k]*V[1][k][j]for k in range(h)) if live(j,i,m-1,ps[2],mk[2])else 0
      for j in range(h)]for i in range(h)]
  for i0,j0 in product(range(2),repeat=2):
   if masks[2]>>(2*j0+i0)&1:
    for i,j in product(range(h),repeat=2):C[h*i0+i][h*j0+j]+=Z[i][j]
 return [[C[K[0][i]][K[2][j]]if live(j,i,m,out[2],mk[2])else 0 for j in range(n)]for i in range(n)]
def check(R):
 s,h=R['s'],R['c'];S=phase(s);checks=0
 rng=Random(s*h+642)
 for m in range(2,6):
  n=2**m
  A,B=[[ [rng.randrange(-7,8)if live(i,j,m,S[g],mk[g])else 0 for j in range(n)]for i in range(n)]for g in range(2)]
  X=mat(A,B,m,R['terms'],S,h)
  for i,j in product(range(n),repeat=2):
   v=sum(A[i][k]*B[k][j]for k in range(n))if live(j,i,m,S[2],mk[2])else 0
   assert X[i][j]==v,(s,h,m,i,j)
   checks+=1
 return checks
if __name__=="__main__":
 R=json.loads((P/'F639_EXACT_GHOST_RECTANGLE_STENCILS.json').read_text())
 T=[]
 for d in R:T.append([d['s'],d['c'],check(d)])
 (P/'F642_EXACT_GHOST_LOOKAHEAD_PHYSICAL_REPLAY.json').write_text(json.dumps(T,indent=1)+'\n')
 print('exact signed outputs',sum(x[2]for x in T),'witnesses',len(T))
