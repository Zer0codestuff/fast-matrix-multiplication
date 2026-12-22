#!/usr/bin/env python3
'''Compress candidate active supports at five crossings by physical circuit peeling.'''
from pathlib import Path
from itertools import combinations
from collections import Counter
import json
from fmm_a2103_quad_crossing_native_circuits import bitrows

E=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));J=json.load(open('FMM-A2105-quad-crossing-native-five-overcovers.json'));K=json.load(open('FMM-A2105-quad-crossing-large-overcovers.json'));P=E['packets'];H={i for i,G in enumerate(P)if len(G)>1};B=[{sum(1<<j for j in T)for T,V in S} for S in J['C']]
X=sum(1<<i for i in H)

def check(I):
    s=sum(1<<i for i in I);sub=s;cover=[0]*3
    while sub:
        if sub.bit_count()>=3:
            for k in range(3):
                if sub in B[k]:cover[k]|=sub
        sub=(sub-1)&s
    tw=cover[0]&cover[1] | cover[0]&cover[2] | cover[1]&cover[2]
    if s&~X&~tw:return None
    high=s&X
    if not high:return None # pure active residual separately A2104 and A2109
    must=high&~tw
    return [I,list(bitrows(must)),[list(bitrows(c))for c in cover]]

def main():
    R=[]
    for k in range(3,7):
        if k<=4:
            T=set()
            for h in H:
                for J0 in combinations([i for i in range(len(P)) if i!=h],k-1):T.add(tuple(sorted(J0+(h,))))
        else:T=list(map(tuple,J['all_modes'] if k==5 else K[str(k)]))
        S=[w for I in sorted(T) if (w:=check(I)) is not None]
        print(k,'total',len(T),'not peeled',len(S), 'profile',sorted(Counter((sum(i in H for i in I),len(M))for I,M,_ in S).items()),flush=True);R.extend(S)
    W=dict(source=E['source'],non_singletons=sorted(H),supports=R)
    Path('FMM-A2110-fifth-crossing-supports-result.json').write_text(json.dumps(W,separators=(',',':'))+'\n')

if __name__=='__main__':main()
