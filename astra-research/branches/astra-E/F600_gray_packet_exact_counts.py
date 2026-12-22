#!/usr/bin/env python3
"""Exact histogram replay for a Gray packet from its finite policy DAG."""
from pathlib import Path
from functools import lru_cache
from itertools import product
import json
p=Path(__file__).parent
gl=json.loads((p/'F588_ALL_STRASSEN_GL2_SUPPORTS.json').read_text())
co=json.loads((p/'F588_MASK_AUTOMATA_SCREEN.json').read_text())
T=[co['templates'][0]]+[x for x,w in gl['patterns']]
marker=(0,2,3)
pi={}
for ln in (p/'F599_GRAY_PACKET_POLICIES.tsv').read_text().splitlines():
    d,s,i=map(int,ln.split())
    if d<=12:pi[d,s]=i
def trans(P,a,mark):
    ans=0
    for s in range(4):
        if a>>s&1:
            W=sum(1<<(b^s) for b in range(4) if P>>b&1)
            if s==0:W &= ~(1<<mark)
            ans|=W
    return ans
L=[[[trans(P,a,m) for a in range(16)] for P in range(16)] for m in marker]
def Ps(s):return s>>8,s>>4&15,s&15
def encode(P):return (P[0]<<8)|(P[1]<<4)|P[2]
def live(P):
    return any(P[0]>>(2*i+k)&1 and P[1]>>(2*k+j)&1 and P[2]>>(2*j+i)&1 for i,k,j in product((0,1),repeat=3))
starts=[encode(tuple(15^(1<<m if q>>(2-g)&1 else 0) for g,m in enumerate(marker))) for q in range(8)]
@lru_cache(None)
def hist(d,s):
    P=Ps(s);out=[0]*8
    for row in T[pi[d,s]]:
        if d==1:
            S=[a&b for a,b in zip(P,row)]
            if all(S):
                flag=sum((S[g]==1<<m)<<(2-g) for g,m in enumerate(marker))
                out[flag]+=1
        else:
            Y=tuple(L[g][P[g]][row[g]] for g in range(3))
            if live(Y):
                child=hist(d-1,encode(Y))
                out=[a+b for a,b in zip(out,child)]
    return tuple(out)
vals={d:[hist(d,s) for s in starts] for d in range(1,11)}
base=json.loads((p/'F593_STRIDE2_EXACT_ALL_PHASES.json').read_text())
show=[]
for d in range(1,11):
    h=vals[d][0]
    by=[sum(h[f] for f in range(8) if f.bit_count()==k) for k in range(4)]
    def f(l):
        x=l*l
        a=18/(x-19); b=(12+14*a)/x; c=(8+6*a)/x
        return sum(k*v for k,v in zip(by,(1,a,b,c))) - l**d
    l,r=5.,8.
    for _ in range(90):
        m=(l+r)/2
        if f(m)>0:l=m
        else:r=m
    show.append({'d':d,'term_count_flags_by_degree':by,'root':(l+r)/2})
(p/'F600_GRAY_PACKET_HISTOGRAMS_EXACT.json').write_text(json.dumps({'histograms':vals,'root_hybrid_prices':show},indent=1)+'\n')
print(json.dumps(show,indent=1))
