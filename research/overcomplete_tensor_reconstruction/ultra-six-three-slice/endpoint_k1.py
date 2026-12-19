#!/usr/bin/env python3
"""Replay an explicit 1-parameter family of rank-five 3 x 4 x 4 decompositions."""
from three import *
from boundary import det,interp,gcd,scale
from endpoint import fixture
def main():
 E,F,e=fixture(4,1,6390);A=[r[:4]for r in E[:4]];B=[r[:4]for r in F[:4]]
 k,W,V,T,S=frame(A,B);assert k==1 and len(T)==len(S)==2
 i0=None
 for i,j in C(range(4),2):
  g=[]
  for t in (0,1,2):
   a=[x+t*y for x,y in zip(*T)];LM=mm(W,tr([a[:2],a[2:]]))
   g.append(det([LM[i],LM[j]]))
  if any(g):i0=i,j;break
 assert i0
 p=[];chosen=[]
 for t in range(12):
  a=[x+t*y for x,y in zip(*T)];LM=mm(W,tr([a[:2],a[2:]]));h=det([LM[i]for i in i0])
  if not h:continue
  q=complete(A,B,W,V,[a]);assert q["status"]=="commuting extension"
  if not p:
   N=q["extension"][0];char=interp([det(sub(scale(I(5),j),N))for j in range(6)])
   assert len(gcd(char,[i*v for i,v in enumerate(char)if i]))==1
  p.append(str(h));chosen.append(t)
  if len(p)==5:break
 assert len(p)==5
 print(json.dumps({"n":4,"rank":5,"seed":6390,"minor_rows":i0,"five_commuting_parameter_checks":chosen,"nonzero_minor_values":p,"squarefree_characteristic_polynomial_ascending":char,"polynomial_residual_degree_at_most":4},default=str,indent=2))
if __name__=="__main__":main()
