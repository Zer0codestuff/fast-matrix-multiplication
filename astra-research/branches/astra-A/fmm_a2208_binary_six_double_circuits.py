#!/usr/bin/env python3
"""Exact F2 orbit census of actual core's only unresolved size-six crossing profile."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import Counter
import json

def rk(A):
 d={}
 for x in A:
    while x:
       i=x&(-x)
       if i not in d:d[i]=x;break
       x^=d[i]
 return len(d)

def dyad(a,b,d=2):return sum(b<<(d*i)for i in range(2)if a>>i&1)
def tens(a,b,c):
 d=dyad(b,c);return ((d if a&1 else 0)|(d<<4 if a&2 else 0))

def main():
 P=list(product((1,2,3),repeat=3));T=list(map(lambda p:tens(*p),P));I={p:i for i,p in enumerate(P)}
 add=lambda id: __import__('functools').reduce(int.__xor__,(T[i]for i in id),0)
 S=[];classes=Counter();K=[]
 for J in combinations(range(27),6):
    if add(J):continue
    M=[P[i]for i in J]
    if min([rk([p[h]for p in M])for h in range(3)])!=2:continue
    if rk([dyad(a,b)for a,b,c in M])!=4 or rk([dyad(b,c)for a,b,c in M])!=4:continue
    Z=[]
    for b in (1,2,3):
       m=0;q=0
       for a,y,c in M:
          if y==b:m^=dyad(a,c);q+=1
       Z.append((q,m))
    assert len({m for q,m in Z})==1
    if not Z[0][1]:continue # can uncross every group separately
    rmat=rk([(Z[0][1]>>(i*2))&3 for i in range(2)])
    dem=sizes=tuple(sorted(q for q,m in Z))
    classes[rmat,dem,rk([dyad(a,c)for a,b,c in M])]+=1
    S.append(J)
 print('independent exact group counts',dict(classes),flush=True)
 V=set(S);R=[]
 for J in S:
    if J not in V:continue
    orbit=set()
    for pa,pb,pc in product(permutations((1,2,3)),repeat=3):
       K0=tuple(sorted(I[pa[P[i][0]-1],pb[P[i][1]-1],pc[P[i][2]-1]]for i in J))
       orbit.add(K0)
    assert orbit<=set(S)
    V-=orbit
    M=[P[i]for i in J]
    R.append(dict(representative=M,orbit=len(orbit),rank_AC=rk([dyad(a,c)for a,b,c in M]),
                  group_sizes=[sum(b==k for a,b,c in M)for k in (1,2,3)],
                  exact_projected_Q=__import__('functools').reduce(int.__xor__,(dyad(a,c)for a,b,c in M if b==1),0)))
 print('orbits',R,flush=True)
 Path('FMM-A2208-six-doubles-binary-orbits.json').write_text(json.dumps(dict(total=len(S),orbits=R),indent=2)+'\n')
if __name__=='__main__':main()
