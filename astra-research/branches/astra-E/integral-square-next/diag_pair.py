#!/usr/bin/env python3
"""Signed cross-pair diagonal projective matches, without changing any local tensor."""
from correction_packet import L,perfect,H,sh
import numpy as np
from itertools import product,combinations
import json
from collections import Counter
import math
V=np.array(L,dtype=np.int64)
def ray(v):
    c=math.gcd(*map(int,v))
    if next(u for u in v if u)<0:c=-c
    return tuple(int(u)//c for u in v)

def fuse3(F):
    # Each equality is a legal two-fixed-leg merge on the full diagonal cohort.
    R=[tuple(tuple(z)for z in U)for U in F]
    for a in range(3):
        b,c=(a+1)%3,(a+2)%3;B={}
        for A in R:
            x,y,z=A[a],A[b],A[c]
            u=math.gcd(*y);v=math.gcd(*z)
            if next(k for k in y if k)<0:u=-u
            if next(k for k in z if k)<0:v=-v
            y,z=tuple(k//u for k in y),tuple(k//v for k in z)
            key=y,z
            if key not in B:B[key]=[0]*4
            for i,k in enumerate(x):B[key][i]+=u*v*k
        R=[]
        for (y,z),x in B.items():
            if not any(x):continue
            u=[None]*3;u[a],u[b],u[c]=tuple(x),y,z;R.append(tuple(u))
    return R
def main():
    F=Counter();K=[]
    for h in range(7):
      for U in perfect([i for i in range(7)if i!=h]):
        for d in product((False,True),repeat=3):
          P=tuple(v[::-1]if w else v for v,w in zip(U,d))
          for s in product([(a,b,a*b)for a,b in product((1,-1),repeat=2)],repeat=3):
            X=[V[i]+V[j]*np.asarray(z)[:,None]for (i,j),z in zip(P,s)]
            k=len(fuse3(X));F[k]+=1
            X0=[tuple(ray(v)for v in z)for z in X]
            o0=tuple(ray(v)for v in V[h])
            left_match=[(i,a)for i,x in enumerate(X0)for a in range(3)if all(x[b]==o0[b]for b in range(3)if b!=a)]
            if k<3 or left_match:
                K.append(dict(leftover=h,pairs=P,signs=s,active_after_fuse=k,leftover_matches=left_match))
    R=dict(cases=sum(F.values()),diagonal_active_hist=sorted(F.items()),any_matches=len(K),
         cross_pair_strict=sum(q['active_after_fuse']<3 for q in K),leftover_match=sum(bool(q['leftover_matches'])for q in K),
         cases_details=K)
    f=H/'diag-pair-search.json';f.write_text(json.dumps(R,separators=(',',':'))+'\n')
    print({k:v for k,v in R.items()if k!='cases_details'},sh(f))
if __name__=='__main__':main()
