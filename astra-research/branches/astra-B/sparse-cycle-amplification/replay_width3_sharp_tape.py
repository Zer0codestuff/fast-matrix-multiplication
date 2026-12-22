"""Full integer coefficients of the private sharp width-three chart."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import json
HERE=Path(__file__).parent
def check(k):
 d=2
 while comb(d,2)<k:d+=1
 R=list(combinations(range(d),2))[:k]
 P=[]
 for v in range(d):
  L=[(j,R[j].index(v))for j in range(k)if v in R[j]]
  P.append(([(3*j+c,1)for j,c in L],[(3*j+c,-1)for j,c in L],
            [(i,-1)for i in range(k)if v in R[i]]))
 for i,E in enumerate(R):
  A=[(3*i+2,1)];B=[(3*i+2,1)]
  for j,F in enumerate(R):
   if j==i:continue
   I=set(E)&set(F)
   if I:
    assert len(I)==1;v=next(iter(I));c=F.index(v)
    A.append((3*j+c,1));B.append((3*j+c,-1))
  P.append((A,B,[(i,1)]))
 Z=Counter()
 for A,B,W in P:
  assert len({j for j,c in A})==len(A) and len({j for j,c in B})==len(B)
  for a,x in A:
   for b,y in B:
    for c,z in W:Z[a,b,c]+=x*y*z
 U={k:v for k,v in Z.items()if v and k[0]//3==k[1]//3}
 assert U=={(3*i+c,3*i+c,i):1 for i in range(k)for c in range(3)}
 O={k:v for k,v in Z.items()if v and k[0]//3!=k[1]//3}
 assert set(O.values())<=set((-1,1))
 return dict(k=k,d=d,private_gates=len(P),cross_errors=len(O),cross_pairs=len({(a//3,b//3)for a,b,c in O}),
             ordered_universe=(3*k)**2*k)
def main():
 L=[check(k)for k in (3,4,8,16,32,64,100)]
 for o in L:print(o,flush=True)
 (HERE/'MULTILANE-PRIVATE-CHAR2-QUADRATIC-BOUND-REPLAY.json').write_text(json.dumps(L,indent=2)+'\n')
if __name__=='__main__':main()
