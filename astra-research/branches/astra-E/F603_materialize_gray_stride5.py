#!/usr/bin/env python3
"""Flatten the exact five-bit Gray root program into physical sparse trace factors."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import contextlib,io,json
with contextlib.redirect_stdout(io.StringIO()):
 from F593_materialize_stride2_masks import make,D
p=Path(__file__).parent
rows=json.loads((p/'F602_GRAY_STRIDE5_ROOT_POLICY_DAG.json').read_text())
dag={(row['remaining'],row['state']):row for row in rows}
templates={i:make(i) for i in {v['template'] for v in rows}}
assert set(templates)=={0,1,12}
def paths(d,s):
    node=dag[d,s]
    for r,ch in zip(templates[node['template']],node['children']):
        if ch is None:continue
        if d==1:yield (r,)
        else:
            for src in paths(d-1,ch):
                yield (r,)+src
def gray(a):
    s=0;z=0
    for b in range(5):s^=a>>b&1;z|=s<<b
    return z
P=[gray(a) for a in range(32)]
assert len(set(P))==32
def can(a,b,mask):
    old=False
    for k in range(4,-1,-1):
        now=bool((mask>>(2*(a>>k&1)+(b>>k&1)))&1)
        if old and now:return False
        old=now
    return True
def factor(g,leaf):
    data=[(0,0,Q(1))]
    for r in leaf:
        ans=[]
        for k,u in enumerate(r[g]):
            if u:
                for a,b,v in data:
                    ans.append((2*a+(k>>1),2*b+(k&1),u*v))
        data=ans
    out=[]
    for a0,b0,v in data:
        a,b=P[a0],P[b0]
        if can(a,b,D[g]):
            assert v.denominator==1
            out.append((32*a+b,int(v)))
    return sorted(out)
words=[tuple(factor(g,l) for g in range(3)) for l in paths(5,4095)]
assert len(words)==11392 and all(all(t) for t in words)
max_sz=max(len(f) for t in words for f in t)
contribs=sum(len(a)*len(b)*len(c) for a,b,c in words)
hist=[0]*8
for r in words:
    f=0
    for g,M in enumerate(r):
        if all(D[g]>>(2*(x//32&1)+(x%32&1))&1 for x,v in M):
            f|=1<<(2-g)
    hist[f]+=1
assert hist==[6160,1744,1744,0,1744,0,0,0],hist
with (p/'F603_GRAY_STRIDE5_ROOT_FMMZ.txt').open('w') as f:
    f.write('32 32 32 '+str(len(words))+'\n')
    for t in words:
        for u in t:
            f.write(str(len(u))+' '+' '.join(str(v) for pair in u for v in pair)+'\n')
print(json.dumps({'rank_one_terms':len(words),'max_factor_support':max_sz,'expanded_product_coefficient_terms':contribs,
                  'hist_flags':hist},indent=2))
