#!/usr/bin/env python3
"""Exact scalar projector moments and comparison of the two optimized gauge orbits."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import json
from verify_D823_DPS48_stochastic_rounding_variance import load

def transpose(x):return list(zip(*x))
def mul(x,y):return [[sum(s*t for s,t in zip(a,b)) for b in transpose(y)]for a in x]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def norm(x):return sum(y*y for r in x for y in r)
def scaled(x,a):return [[a*b for b in r]for r in x]
def plus(x,y):return [[a+b for a,b in zip(u,v)]for u,v in zip(x,y)]
def zmat():return [[Q(0)]*4 for _ in range(4)]
def reshape(t):return [list(t[i:i+4])for i in range(0,16,4)]
def rank1(M):
 return all(M[i][j]*M[k][l]==M[i][l]*M[k][j]for i,j,k,l in product(range(4),repeat=4))
def rank(M):
 A=[list(v)for v in M];k=0
 for j in range(len(A[0])):
  hit=next((i for i in range(k,len(A))if A[i][j]),None)
  if hit is None:continue
  A[k],A[hit]=A[hit],A[k];q=A[k][j];A[k]=[w/q for w in A[k]]
  for i in range(k+1,len(A)):
   z=A[i][j];A[i]=[x-z*y for x,y in zip(A[i],A[k])]
  k+=1
 return k

def main():
 T=[tuple(map(reshape,t))for t in load()];L=[zmat()for _ in range(3)];R=[zmat()for _ in range(3)];pl=[zmat(),zmat()];pr=[zmat(),zmat()];
 ranks=[set()for _ in range(3)];n0=Q(0);n1=Q(0)
 for a,b,c in T:
  t=(a,b,c);N=list(map(norm,t));x=mul(a,b);n=norm(x);n0+=N[0]*N[1]*N[2];n1+=n*N[2]
  for k in range(3):
   j=(k-1)%3;v=[i for i in range(3)if i!=k];u=[i for i in range(3)if i!=j]
   L[k]=plus(L[k],scaled(mul(t[k],transpose(t[k])),N[v[0]]*N[v[1]]));R[k]=plus(R[k],scaled(mul(transpose(t[j]),t[j]),N[u[0]]*N[u[1]]))
   if rank1(t[k]):
    z=next(q for q in transpose(t[k])if any(q));p=next(x for x in z if x);ranks[k].add(tuple(x/p for x in z))
  pl[0]=plus(pl[0],scaled(mul(x,transpose(x)),N[2]));pr[0]=plus(pr[0],scaled(mul(transpose(c),c),n))
  pl[1]=plus(pl[1],scaled(mul(c,transpose(c)),n));pr[1]=plus(pr[1],scaled(mul(transpose(x),x),N[2]))
 assert L==R and pl==pr and (n0,n1)==(512,192)
 conn=[]
 for U in ranks:
  v=list(sorted(U));stack=[v[0]];seen=set(stack)
  while stack:
   r=stack.pop()
   for s in v:
    if s not in seen and dot(r,s):stack.append(s);seen.add(s)
  conn.append([len(v),rank(v),len(seen)])
 z=[]
 for k in range(1,7):
  d=4**k;F=Q(512)**k;P=Q(192)**k;FF=Q(40000,81)**k;PP=Q(1936,9)**k
  assert d*P>F and d*PP>FF
  x=(F+2*P)/(d**3*(d+2));y=(FF+2*PP)/(d**3*(d+2))
  assert (x<y)==(k<3)
  z.append(dict(L=k,d=d,DPS_Haar_f=str(x),Strassen_orbit_Haar_f=str(y),preferred='DPS48'if x<y else 'nested_Strassen'))
 assert Q(512)>Q(1936,9)+192
 def labels(X):return [[list(map(str,r))for r in m]for m in X]
 out=dict(Phi_moments=labels(L),Psi_moments=labels(pl),projective_outgoing_rank1_counts_rank_and_connected_size=conn,macro_width_comparison=z)
 Path('verify-D847-dps-entangling-minimax.json').write_text(json.dumps(out,indent=2)+'\n')
 print(json.dumps({k:v if k!='macro_width_comparison' else v[:3]for k,v in out.items()}),flush=True)
if __name__=='__main__':main()
