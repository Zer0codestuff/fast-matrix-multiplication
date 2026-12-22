#!/usr/bin/env python3
"""Double Koszul of the actual 6³/153 17-product tensor, incl genuine bidegree."""
from pathlib import Path
from itertools import combinations,permutations
from math import comb
from fractions import Fraction
import json,time
from fmm_a2190_core17_slice_cotangent_weight_lp import tensor
from fmm_a1992_KW_rank153_F2_mod4_audit import rank

def combin(n,p):return [sum(1<<j for j in c)for c in combinations(range(n),p)]

def matrix(W,d,a,b,p,q):
 c=3-a-b;m,n,k=d[a],d[b],d[c]
 A=combin(m,p); B=combin(n,q)
 U={x:i for i,x in enumerate(combin(m,p+1))};V={x:i for i,x in enumerate(combin(n,q+1))}
 L=[[list()for _ in range(n)]for i in range(m)]
 for t in W:L[t[a]][t[b]].append(t[c])
 for s in A:
    P=[i for i in range(m)if not(s>>i&1)]
    for t in B:
        X=0
        for i in P:
          h=U[s|1<<i]*len(V)
          for j in range(n):
             if t>>j&1 or not L[i][j]:continue
             z=(h+V[t|1<<j])*k
             for x in L[i][j]:X^=1<<(z+x)
        yield X

def main():
 J=next(x for x in json.load(open('FMM-A2146-open-direct-components-jobs.json'))if x['n']==17);d=J['d'];W=tensor(J['terms'])
 O=[];start=time.monotonic()
 for a in range(3):
  for b in range(a+1,3):
   c=3-a-b;m,n,k=d[a],d[b],d[c]
   for p in range(m):
    for q in range(n):
      cap=comb(m-1,p)*comb(n-1,q);L=comb(m,p)*comb(n,q);V=comb(m,p+1)*comb(n,q+1)*k
      if min(L,V)<=16*cap:continue
      ts=time.monotonic()
      N=rank(matrix(W,d,a,b,p,q))
      O.append(dict(a=a,b=b,p=p,q=q,rk=N,term_rank=cap,shape=[L,V]));print(O[-1],float(Fraction(N,cap)),round(time.monotonic()-ts,2),flush=True)
     # empty
 Path('FMM-A2194-double-koszul-result.json').write_text(json.dumps(O,indent=2)+'\n')

if __name__=='__main__':main()
