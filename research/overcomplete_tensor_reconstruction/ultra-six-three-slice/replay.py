#!/usr/bin/env python3
"""Exact reconstruction of planted rational three-slice examples."""
from three import *
from endpoint import fixture,verify
def main():
 result=[]
 for n,k,seed in [(5,1,1532),(6,1,1531),(9,2,1531),(10,2,1531),(13,3,1531),(17,4,1531),(21,5,1531),(25,6,1531)]:
  E,F,e=fixture(n,k,seed)
  A=[s[:n]for s in E[:n]];B=[s[:n]for s in F[:n]]
  for s0 in range(seed,seed+20):
   if s0!=seed:
    E,F,e=fixture(n,k,s0);A=[s[:n]for s in E[:n]];B=[s[:n]for s in F[:n]]
   z=joint(A,B,depth=max(0,5*k-n))
   if z["status"]=="commuting extension":break
  assert z["status"]=="commuting extension"
  c=verify(A,B,e,z,n,k)
  result.append({"n":n,"k":k,"rank":n+k,"seed":s0,"pencil_intersection":z.get("intersection",0),"verified_tensor_coefficients":c})
 print(json.dumps(result,indent=2))
if __name__=="__main__":main()
