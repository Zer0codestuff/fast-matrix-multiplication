"""Re-expand the two rank-nine four-plane orbits, with no imported scheme."""
from itertools import product
from pathlib import Path
import argparse,json
from fmm_a557_four_plane_row_retractions import cube
from fmm_a558_four_plane_output_code_slack import conv

def remap(x,L):
 a=0
 for i,v in enumerate(L):
  if x>>i&1:a^=v
 return a

def make(E):
 T,cv=cube(E)
 C=[1,2]
 A=[1<<(2*i+t)for i,t in product((1,2),range(2))]
 W=[1<<(2*j+t)for j,t in product(C,range(2))]
 V=[cv(1<<(3*i+j))for i,j in product((1,2),C)]
 S=[(9,9,9),(12,12,1),(1,10,12),(8,5,3),(3,3,8),(5,8,5),(10,1,10)]
 X=[(remap(a,A),remap(b,V),remap(c,W))for a,b,c in S]
 j=0
 for t in range(2):
  if E[0]==1:
   X.append((1<<(4+t),cv(1<<6),1<<t))
  else:X.append((1<<t,cv(1),1<<t))
 assert len(X)==9 and all(all(x)for x in X) and conv(X)==conv(T)
 return X
def main():
 P=argparse.ArgumentParser();P.add_argument('out',type=Path);a=P.parse_args()
 E=[[1,2,4,8],[2,4,8,64]]
 with a.out.open('x')as f:json.dump(dict(field='F2',proof='explicit embedded binary Strassen plus two scalar/dot-product terms; compares every tensor coefficient',records=[dict(E=e,factors=make(e))for e in E]),f,indent=2);f.write('\n')
if __name__=='__main__':main()
