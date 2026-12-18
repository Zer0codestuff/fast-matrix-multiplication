"""Exact support relaxation for 7 internal-cyclic orbits + 1 fixed of MM_3.
Each seed has at most one nonzero entry in each of 3 degree pieces, in each factor.
Arbitrary nonzero coefficients/characteristic are allowed when applying the filter.
"""
from itertools import product, combinations
from collections import Counter, defaultdict
from pathlib import Path
import json

GOOD_KEYS=[(p,q,i,(i+p)%3,(i+p+q)%3) for p,q,i in product(range(3),repeat=3)]
GOOD_ID={x:i for i,x in enumerate(GOOD_KEYS)}
BAD_KEYS=[x for x in product(range(3),repeat=5) if x not in GOOD_ID]
BAD_ID={x:i for i,x in enumerate(BAD_KEYS)}
ALL=(1<<27)-1

def bits(m):
    while m:
        lo=m&-m;yield lo;m-=lo

H=[];Lo=defaultdict(set); stat=Counter()
seeds=list(product(range(-1,3),repeat=3))
for f,g,h in product(seeds,repeat=3):
    G=B=0
    for p,q in product(range(3),repeat=2):
        v=(p,q,f[p],g[q],h[(-p-q)%3])
        if min(v)<0: continue
        if v in GOOD_ID:G|=1<<GOOD_ID[v]
        else:B|=1<<BAD_ID[v]
    w=G.bit_count()
    stat[w]+=1
    if w==4:H.append((G,B,(f,g,h)))
    elif w>=2:Lo[G].add(B)
assert max(stat)==4 and len(H)==54
H.sort()
LO_G3={g:sorted(b) for g,b in Lo.items() if g.bit_count()==3}
counts=Counter()
mins=defaultdict(lambda:216)
solutions=[]
def add(once,many,B):
    return (once^B)&~many, many|(once&B)
def feasible(g,once):
    return (ALL^g).bit_count()+once.bit_count()<=1
def audit(k,path,g,once,many):
    counts[k,'leaf']+=1
    mins[k,'min_high_bad_single']=min(mins[k,'min_high_bad_single'],once.bit_count())
    L=ALL^g
    if k==7:
        if feasible(g,once):solutions.append((path,(),g,once))
    elif k==6:
        if once.bit_count()>7:return
        counts[k,'bad_filter']+=1
        for g1,Bs in Lo.items():
            if (L&~g1).bit_count()>1: continue
            for b1 in Bs:
                c1,d1=add(once,many,b1)
                counts[k,'low_tests']+=1
                if feasible(g|g1,c1):solutions.append((path,((g1,b1),),g|g1,c1))
    else:
        if once.bit_count()>12:return
        counts[k,'bad_filter']+=1
        Masks=[a|b|c for a,b,c in combinations(bits(L),3)]
        for g1 in Masks:
            for b1 in LO_G3.get(g1,[]):
                c1,d1=add(once,many,b1)
                if c1.bit_count()>6:continue
                for g2 in Masks:
                    if g2<=g1 or g1&g2:continue
                    for b2 in LO_G3.get(g2,[]):
                        counts[k,'low_tests']+=1
                        c2,d2=add(c1,d1,b2)
                        if feasible(g|g1|g2,c2):solutions.append((path,((g1,b1),(g2,b2)),g|g1|g2,c2))

def visit(k,start,path,g,once,many):
    remaining=k-len(path)
    if not remaining:
        audit(k,path,g,once,many);return
    for j in range(start,len(H)-remaining+1):
        Gj,Bj,_=H[j]
        gj=g|Gj
        if gj.bit_count()+4*(remaining-1)+3*(7-k)+1<27:continue
        c,d=add(once,many,Bj)
        visit(k,j+1,path+(j,),gj,c,d)

if __name__=="__main__":
    for k in (5,6,7):
        visit(k,0,(),0,0,0)
    out={"seeds_by_n_good":dict(stat),"distinct_low_supports":sum(len(B) for B in Lo.values()),
         "counts":[(list(key),v) for key,v in sorted(counts.items())],
         "mins":[(list(key),v) for key,v in sorted(mins.items())],
         "support_candidates":len(solutions),"witnesses":solutions[:30]}
    Path('C-FMM-46-orbit22-onehot-result.json').write_text(json.dumps(out,indent=2))
    print(json.dumps({k:v for k,v in out.items() if k!='witnesses'},indent=2))
