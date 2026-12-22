"""Independent take/reject support search and brute-force small controls."""
from itertools import product
from pathlib import Path
import json,subprocess,random
from fmm_a2035_KW_mixed_bank_152 import load
from fmm_a2027_KW_nonuniform_sections import dyad,nullspace,components
from collections import Counter

def check(rows,target,limit=8000000,ms=65000):
 raw=(len(rows),target,limit,ms,*(v for x in rows for v in x))
 p=subprocess.run(['./fmm_a2048_KW_dual_bank_independent'],input=' '.join(map(str,raw))+'\n',text=True,capture_output=True,check=True)
 return list(map(int,p.stdout.split()))

def main():
 R=[]
 rng=random.Random(2048)
 for _ in range(80):
  d=rng.randrange(1,5);w=rng.randrange(1,4)
  V=[(rng.randrange(1,1<<d),rng.randrange(1<<w),rng.randrange(1,5))for _ in range(rng.randrange(3,14))]
  r0=0
  for P in product(range(1<<w),repeat=d):
   def row(x):
    y=0
    for j in range(d):
     if x>>j&1:y^=P[j]
    return y
   r0=max(r0,sum(t for x,y,t in V if row(x)==y))
  assert check(V,r0,100000,1000)[0]==2 and check(V,r0+1,100000,1000)[0]==0
 print('160 complete brute-force controls passed',flush=True)
 A=load()
 for h in range(3):
  a,b=(h+1)%3,(h+2)%3;B={}
  for k,(_,F)in enumerate(A):
   for t in F:
    x,y=t[a],t[b];f,w=B.setdefault((x,y),(t.copy(),[0]*len(A)))
    w[k]^=t[h]
  T=[[t[j]if j!=h else w[0]for j in range(3)]for t,w in B.values()]
  V=[dyad(t[a],t[b])for t in T];L=nullspace(V);C=components(L,T)
  I,K=max(C,key=lambda p:len(p[1]))
  row={i:sum((k>>i&1)<<j for j,k in enumerate(K))for i in I}
  Hc=Counter((row[i],T[i][h])for i in I);base=sum(not T[i][h]for i in I)
  X=[(x,y,w)for (x,y),w in Hc.items()]
  A0=check(X,base+1)
  o=dict(axis=h,n=len(I),groups=len(Hc),target=base+1,profile=A0);R.append(o);print(o,flush=True)
 with Path('FMM-A2048-KW-dual-bank-independent-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
