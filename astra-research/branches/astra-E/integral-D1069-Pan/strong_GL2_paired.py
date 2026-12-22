#!/usr/bin/env python3
from chart import *
from adaptive import load_prices
from gauge_ragged import flag_options
from ragged_pan import pairbest
from functools import lru_cache

C,K=load_prices(48)
@lru_cache(maxsize=400000)
def delta(s,t):
    v,o,sw=pairbest(s,t)
    return max(0,C[tuple(sorted(s))]+C[tuple(sorted(t))]-v)
@lru_cache(maxsize=350000)
def price(s):
    l=len(s);orig=sum(C[tuple(sorted(a))]for a in s)
    E=[[delta(x,y)if i!=j else 0 for j,y in enumerate(s)]for i,x in enumerate(s)]
    @lru_cache(None)
    def r(mask):
        if not mask:return 0
        e=mask&-mask;i=e.bit_length()-1;mask^=e
        best=r(mask)
        for j in range(i+1,l):
            if (mask>>j&1) and E[i][j]:best=max(best,E[i][j]+r(mask^(1<<j)))
        return best
    return orig-r((1<<l)-1)

def main():
    F=[]
    for z in load():
        if z['rank']!=7 or z['format']!=[2]*3:continue
        try:T=parse(z)
        except (ValueError,AssertionError,IndexError):continue
        if T is not None:F.append((z['file'],T))
    @lru_cache(None)
    def option(f,d,n):return flag_options(F[f][1],d,n)
    out=[]
    targets=json.loads((H/'fast-matched-pairs.json').read_text())['strict']
    arg={tuple(map(int,x.split(',')))for x in sys.argv[1:]}
    for x in targets:
        t=tuple(x['target'])
        if arg and t not in arg:continue
        best=x['GL2_no_pair'];z=x['recipe'];n=0
        for tt in sorted(set(itertools.permutations(t))):
            for f,_ in enumerate(F):
                for a,b,c in itertools.product(*(option(f,d,n) for d,n in enumerate(tt))):
                    n+=1;s=tuple(zip(a[0],b[0],c[0],strict=True));p=price(s)
                    if p>=best:continue
                    best=p
                    z=dict(shape=tt,source=F[f][0],widths=[a[1][0],b[1][0],c[1][0]],gauges=[a[1][1],b[1][1],c[1][1]],child_shapes=s)
        out.append(dict(shape=t,public_paired_GL2=best,proposal=x['candidate']['hybrid'],recipe=z,profiles=n))
        print(out[-1],flush=True)
        (H/'strong-GL2-paired.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
