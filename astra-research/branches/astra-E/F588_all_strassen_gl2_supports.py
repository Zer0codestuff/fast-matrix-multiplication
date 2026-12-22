#!/usr/bin/env python3
"""Complete support patterns of trace-compatible GL2^3 Strassen isotopes over Q/C."""
from itertools import product, permutations
from math import gcd
import contextlib,io,json
from pathlib import Path
with contextlib.redirect_stdout(io.StringIO()):
    from F573_verify_cyclic_mixed_scc import STRASSEN,CLASSICAL

def norm(u):
    a,b=u
    g=gcd(a,b)
    assert g>0
    if a<0 or a==0 and b<0:g=-g
    return (a//g,b//g)

def info(m):
    a,b,c,d=m
    if a*d-b*c:
        assert m==(1,0,0,1)
        return None
    u=norm((a,c) if a or c else (b,d))
    w=(a,b) if a or b else (c,d)
    return u,norm((-w[1],w[0]))

def trace(terms):
    for u,v,w in terms:
        yield (u,v,tuple(w[2*i+j] for j,i in product(range(2),repeat=2)))

params=[tuple(info(m) for m in r) for r in trace(STRASSEN)]
assert len([r for r in params if r==(None,None,None)])==1
known=sorted({l for row in params for block in row if block for l in block})
lookup={v:i for i,v in enumerate(known)}
params=[tuple(tuple(lookup[l] for l in block) if block else None for block in r) for r in params]
edges=((0,1),(1,2),(2,0))

def configs(seq,fresh):
    if len(seq)==6:
        yield tuple(zip(seq[::2],seq[1::2]))
    else:
        for i in range(len(known)+fresh+1):
            if len(seq)%2 and seq[-1]==i: continue
            yield from configs(seq+[i],fresh+(i==len(known)+fresh))

def calc(cfg):
    template=[]
    for row in params:
        masks=[]
        for (u,v),fac in zip(edges,row):
            mask=0
            for i,j in product(range(2),repeat=2):
                if fac is None:
                    ok=cfg[u][1-i]!=cfg[v][j]
                else:
                    left,kern=fac
                    ok=cfg[u][1-i]!=left and cfg[v][j]!=kern
                if ok:mask|=1<<(2*i+j)
            assert mask>0
            masks.append(mask)
        template.append(tuple(masks))
    return tuple(sorted(template))

def role_rotate(temp,perm):
    new=[]
    for term in temp:
        row=[0]*3
        for edge,mask in zip(edges,term):
            u,v=map(perm.__getitem__,edge)
            if (u,v) in edges:j=edges.index((u,v))
            else:
                j=edges.index((v,u))
                mask=(mask&9)|((mask&2)<<1)|((mask&4)>>1)
            row[j]=mask
        new.append(tuple(row))
    return tuple(sorted(new))

patterns={}
count=0
for cfg in configs([],0):
    t=calc(cfg);patterns[t]=cfg;count+=1
raw_patterns=len(patterns)
for t,cfg in list(patterns.items()):
    for p in permutations(range(3)):
        u=role_rotate(t,p)
        if u not in patterns:patterns[u]=(cfg,p)
out={'raw_symbolic_configs':count,'principal_marked_rays':known,'raw_patterns':raw_patterns,
     'all_patterns_including_phase_role_perms':len(patterns),'patterns':[[t,patterns[t]] for t in sorted(patterns)]}
Path(__file__).with_name('F588_ALL_STRASSEN_GL2_SUPPORTS.json').write_text(json.dumps(out,indent=1)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='patterns'},indent=2))
