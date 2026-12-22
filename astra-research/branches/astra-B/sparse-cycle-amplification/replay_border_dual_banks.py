"""Full integer coefficients of the Laurent dual-bank tape."""
from collections import Counter
from itertools import product
from replay_reciprocal_orbit import S

def main():
 U=(1,1,0,0);V=(0,0,1,1);W=(-1,0,-1)
 C=Counter()
 for A,B,R in S:
  for i,j,k in product(range(4),range(4),range(3)):
   C[i,j,k,U[i]+V[j]+W[k]]+=A[i]*B[j]*R[k]
 D={k:v for k,v in C.items()if v}
 E={(2*i+j,2*k+j,l,0):1 for l,(i,k)in enumerate(((0,0),(1,0),(1,1)))for j in range(2)}
 E.update({(1,2,0,1):1,(1,3,0,1):-1,(0,2,2,1):-1,(1,2,2,1):1})
 assert D==E
 print('All 48 ordered coefficient entries at each Laurent degree -1, 0, 1, 2 checked; degree -1 and 2 zero.')
if __name__=='__main__':main()
