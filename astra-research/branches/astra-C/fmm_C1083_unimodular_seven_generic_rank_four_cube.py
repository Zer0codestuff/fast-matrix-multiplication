#!/usr/bin/env python3
"""Minor gcd certificate: a real/local-field submersive 7-term 4x4x4 chart in every characteristic."""
from random import Random
from math import gcd
import json

def E(j):return tuple(int(k==j) for k in range(4))
def prod(a,b,c):return [x*y*z for x in a for y in b for z in c]
def J_cols(terms):
 return sum(([prod(E(j),b,c) for j in range(4)]+[prod(a,E(j),c) for j in range(4)]+[prod(a,b,E(j)) for j in range(4)] for a,b,c in terms),[])
def pivots(A,p):
 M=[[x%p for x in r] for r in zip(*A)]; piv=[];k=0
 for j in range(len(A)):
  i=next((i for i in range(k,len(M)) if M[i][j]),None)
  if i is None:continue
  M[k],M[i]=M[i],M[k];d=pow(M[k][j],-1,p)
  for i in range(k+1,len(M)):
   c=M[i][j]*d%p
   if c: M[i][j:]=[(x-c*y)%p for x,y in zip(M[i][j:],M[k][j:])]
  piv.append(j);k+=1
  if k==len(M):return piv
 return piv
def det_bareiss(M):
 M=[list(r) for r in M];d=1;sgn=1
 n=len(M)
 for k in range(n-1):
  z=next((i for i in range(k,n) if M[i][k]),None)
  if z is None:return 0
  if z!=k:M[k],M[z]=M[z],M[k];sgn=-sgn
  a=M[k][k]
  for i in range(k+1,n):
   for j in range(k+1,n):
    b=a*M[i][j]-M[i][k]*M[k][j]
    assert b%d==0
    M[i][j]=b//d
   M[i][k]=0
  d=a
 return sgn*M[-1][-1]
rng=Random(1083)
out=[];g=0
for i in range(20000):
 terms=[[E(j)]*3 for j in range(4)] + [[[int((m>>k)&1) for k in range(4)] for m in (rng.randrange(1,16) for _ in range(3))] for _ in range(3)]
 J=J_cols(terms); cols=pivots(J,2)
 if len(cols)<64:continue
 det=det_bareiss(zip(*(J[j] for j in cols)))
 assert det%2==1
 if gcd(g,det)==g: continue
 g=gcd(g,det)
 out.append({'attempt':i,'terms':terms,'minor_columns':cols,'det':det,'gcd':g})
 if g==1:break
assert g==1,(g,out)
print(json.dumps(out,indent=2))
