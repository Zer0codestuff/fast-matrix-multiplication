#!/usr/bin/env python3
"""Exact 5^3 second-order tensor obstruction, and deep square-chain diagnostic."""
from itertools import product
from pathlib import Path
import json
P=Path(__file__).parent
def unit(d,i):
 return [int(i==j) for j in range(d)]
def mat(X,Y):
 return [[sum(a*b for a,b in zip(row,col)) for col in zip(*Y)] for row in X]
def tensor(terms,shape):
 return [sum(a[i]*b[j]*c[k] for a,b,c in terms) for i,j,k in product(*(range(d) for d in shape))]
def schema(x,y,z,w,correction=False):
 X=[[x,1,0],[-1,1,w]];Y=[[y,1],[0,-z],[1,1]]
 star=[(3,0,x),(4,2,w),(0,3,y),(1,4,-z)]
 T=[]
 for k in range(3):T.append((unit(3,k)+[X[j][k] for j in range(2)],unit(3,k)+Y[k],unit(5,0)))
 for l,(i,j,v) in enumerate(star,1):
  C=unit(5,l);C[0]=-v
  T.append((unit(5,i),unit(5,j),C))
 if correction:
  T.append((unit(5,3),unit(5,3),[4,0,0,0,0]))
 return T,star
a,S=schema(1,1,1,1)
T,S=schema(1,1,1,1,True)
def want(i,j,k):
 if k==0:
  if i<3 and j<3:return int(i==j)
  if i<3:return [[0,1],[0,0],[1,1]][i][j-3]
  if j<3:return [[0,1,0],[-1,1,0]][i-3][j]
  return [[5,0],[0,-1]][i-3][j-3]
 return int((i,j)==tuple(S[k-1][:2]))
U=[want(i,j,k) for i,j,k in product(range(5),repeat=3)]
assert tensor(T,(5,5,5))==U
assert all((u-v)%4==0 for u,v in zip(tensor(a,(5,5,5)),U))
assert any((u-v)%8 for u,v in zip(tensor(a,(5,5,5)),U))
counts={}
for m in (2,4,8,16):
 F=[]
 for x,y,z,w in product(range(m),repeat=4):
  X=[[x,1,0],[-1,1,w]];Y=[[y,1],[0,-z],[1,1]]
  N=mat(X,Y)
  if all((a-b)%m==0 for A,B in zip(N,[[5,0],[0,-1]]) for a,b in zip(A,B)):
   assert x==y==z==w and (x*x-5)%m==0
   F.append([x,y,z,w])
 counts[m]=F
assert len(counts[2])==1 and len(counts[4])==2 and counts[8]==counts[16]==[]
deep={}
for r in range(1,14):
 lo=1<<(r+1);hi=2*lo;b=1+lo
 assert pow(1,1<<r,lo)==b%lo
 assert all(pow(s,1<<r,hi)!=b%hi for s in range(1,hi,2))
 deep[r]={'success_mod':lo,'fail_mod':hi,'rhs':b}
out=dict(shape=[5,5,5],tensor_coefficients=U,mod4_seven_terms=a,integer_eight_terms=T,
         filled_star_assignments=counts,square_chain_diagnostics=deep)
(P/'replay_5cube_rank_and_depth_result.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k not in ('tensor_coefficients','mod4_seven_terms','integer_eight_terms')},sort_keys=True))
