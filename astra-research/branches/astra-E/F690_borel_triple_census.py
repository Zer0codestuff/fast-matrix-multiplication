#!/usr/bin/env python3
"""Borel-fixed (111) dimension with both adjacent pair profiles and relaxed opposite diagonal fibers."""
import json,sys
from itertools import product
from F689_borel_pair_census import profile,prolong,constraints,count_rank,coerce,P

def ambient(t):
    es=[(i,j) for i in range(t) for j in range(t) if i!=j]
    wh={e:p for p,e in enumerate(es)}
    H={}
    for i,j in es:
        ns=set()
        for a,b in es:
            if a>=b:continue
            if b==i and j!=a:ns.add((a,j))
            if a==j and i!=b:ns.add((i,b))
        H[i,j]=sum(1<<wh[e] for e in ns)
    out={}
    for s in range(1<<len(es)):
        if s.bit_count()>3*t-4:continue
        S={e for k,e in enumerate(es) if s>>k&1}
        if any(H[e]&s!=H[e] for e in S):continue
        low=[{a:1,b:P-1} for a,b in S if a>b]
        high=[{a:1,b:P-1} for a,b in es if a<b and (a,b) not in S]
        dlow=count_rank(low)
        dhigh=t-1-count_rank(high)
        if dlow>dhigh:continue
        if dlow+len(S)<=3*t-4:
            out[s]={'l':dlow+len(S),'u':dhigh+len(S),'S':S,'high':high}
    return out,es
def paths(t,amb):
    budget=3*t-4
    for a in amb:
        for b in amb:
            if a&b!=b or amb[a]['l']+amb[b]['l']>budget:continue
            for c in amb:
                if a&c!=c or sum(amb[i]['l'] for i in (a,b,c))>budget:continue
                for d in amb:
                    if b&d!=d or c&d!=d:continue
                    p=(a,b,c,d)
                    if sum(amb[i]['l'] for i in p)<=budget<=sum(amb[i]['u'] for i in p):yield p
def rowca(t,p):
    cst=constraints(t,p)
    for v in cst:
        for b in range(2*t):
            yield {(a,b,t*(c//t)+(t-1-c%t)):co for (a,c),co in v.items()}
def rowba(t,p):
    for v in constraints(t,p):
        for c in range(2*t):
            yield {(2*(1-a%2)+(1-a//2),(1-b//t)*t+b%t,c):co for (a,b),co in v.items()}
def rowbc(t,path,amb,es):
    for j,k in product(range(2),repeat=2):
        slot=(1-j)*2+k
        desc=amb[path[slot]]
        for x,y in es:
            if (x,y) not in desc['S']:
                for a in range(4):yield {(a,j*t+x,k*t+y):1}
        for v in desc['high']:
            for a in range(4):yield {(a,j*t+x,k*t+x):co for x,co in v.items()}
def main(t):
    amb,es=ambient(t); ps=list(paths(t,amb))
    r=3*t
    cand=[d for d in profile(t) if min(prolong(t,d,syma) for syma in (True,False))>=r and coerce(t,d,None)]
    ans=[];hist={}
    for i,j in product(range(len(cand)),repeat=2):
        base=[*rowca(t,cand[i]),*rowba(t,cand[j])]
        for k,path in enumerate(ps):
            d=16*t*t-count_rank([*base,*rowbc(t,path,amb,es)])
            hist[d]=hist.get(d,0)+1
            if d>=r:ans.append((i,j,k,d,path))
    print(json.dumps({'t':t,'local':len(amb),'bc_paths':len(ps),'candidates':cand,'hist':hist,'survivors':ans},indent=2))
if __name__=='__main__':main(int(sys.argv[1]))
