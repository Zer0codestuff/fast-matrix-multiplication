#!/usr/bin/env python3
"""Replay and compress all single-tracked scalar projections, before arbitrary mixed-core lift."""
from chart import *
from collections import Counter
import math
def main():
    H0=set();R={};W=[]
    for E in itertools.product(*OPTIONS):
        conf=tuple(((1,k,0),)for k in E)
        A,s,W0=stock(conf,classic);A0=compress(A)
        r=len(A0[0]);w=len(A[0])
        q=tuple(sorted(s))
        v=valid(A0,s)
        if q not in R or r<R[q][0]:R[q]=(r,E,w)
        W.append(dict(shape=s,mask=E,count=w,fused=r,coefficient_count=v))
    print(R,flush=True)
    (H/'scalar-primitives.json').write_text(json.dumps(dict(best=[[s,d]for s,d in sorted(R.items())],rows=W),indent=2)+'\n')
if __name__=='__main__':main()
