#!/usr/bin/env python3
"""Linear relaxation of one invisible quadratic-ramified product at a native pair."""
from collections import Counter
from functools import lru_cache
from itertools import product
import argparse,json,sys
from pathlib import Path
from quadratic import Span,cols,carry,seeds,bits

def audit(T,label):
    J=cols(T);S=Span()
    for x in J:S.put(x)
    W=carry(T);R=S.red(W)
    assert R
    @lru_cache(maxsize=None)
    def band(m,z):
        a,b=[i for i in range(3)if i!=m];s=[256,16,1]
        v=[]
        for i,j in product(range(16),repeat=2):
            v.append(S.red(sum(1<<(s[m]*k+s[a]*i+s[b]*j)for k in bits(z))))
        return tuple(v)
    U=[];RR=Counter();seen=set()
    for n,t in enumerate(T):
        for m in range(3):
            b,c=[i for i in range(3)if i!=m];k=(m,t[b],t[c]);assert k not in seen;seen.add(k)
            v,w=band(b,t[b]),band(c,t[c]);Y=Span()
            for z in v+w:Y.put(z)
            ok=not Y.red(R);RR[(len(Y.p),ok)]+=1
            if ok:U.append([n,m])
    ans={'seed':label,'native_pair_cases':len(T)*3,'surviving_linear_relaxation':U,
         'rank_histogram':{str(k):v for k,v in sorted(RR.items())}}
    print(ans,flush=True)
    return ans

def main():
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('--seed');a.add_argument('--data',type=Path);o=a.parse_args()
    Z=[audit(t,n)for n,t,m in seeds()if not o.seed or o.seed==n]
    if o.data:
        with o.data.open('x')as f:json.dump(Z,f,indent=2);f.write('\n')
if __name__=='__main__':main()
