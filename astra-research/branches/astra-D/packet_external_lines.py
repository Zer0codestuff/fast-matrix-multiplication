"""Find new exact exterior projective factor lines available to a whole rank packet."""
from fractions import Fraction as Q
from verify_tensor import read
from invariant_gauge import val3,norm
from pathlib import Path
from collections import defaultdict
import json
def span(data):
    B={};remain=[]
    for j,f in enumerate(data):
        v=dict(f);c={j:Q(1)}
        for p,(u,r) in B.items():
            w=v.get(p,0)
            if w:
                for i,x in u.items():
                    y=v.get(i,0)-w*x
                    if y:v[i]=y
                    else:v.pop(i,None)
                for i,x in r.items():c[i]=c.get(i,0)-w*x
        if not v: continue
        p=min(v);w=Q(v[p])
        B[p]=({i:x/w for i,x in v.items()},{i:x/w for i,x in c.items() if x})
        remain.append(j)
    return B,remain
def decompose(f,B):
    v=dict(f);c={}
    for p,(u,r) in B.items():
        w=v.get(p,0)
        if w:
            for i,x in u.items():
                y=v.get(i,0)-w*x
                if y:v[i]=y
                else:v.pop(i,None)
            for i,x in r.items():c[i]=c.get(i,0)+w*x
    return {i:str(k) for i,k in c.items() if k} if not v else None
D=Path('../astra-A/FMM-A36-target-first-scheme.json');_,T,_,_,h=read(D)
data=[norm(x,w) for w,*x in T]
asks=[[65,117,147,306]]
with open('packet_smith_barrier_result.json') as f:z=json.load(f)[0]
for mode,r in z['report'].items():
    for q in r['defective_packets']:
        if len(q['ids'])>=2 and q['ids'] not in asks:asks.append(q['ids'])
results=[]
for ids in asks:
    row=[]
    for ax in range(3):
        F=[data[i][1][ax] for i in ids];E,ind=span(F)
        aliens=[]
        for j,(w,a) in enumerate(data):
            if j in ids:continue
            u=a[ax]
            c=decompose(u,E)
            if c is not None:aliens.append(dict(term=j,coords=c,valuation=val3(w),already_present=u in F))
        row.append(dict(axis=ax,axis_dim=len(ind),basis_terms=[ids[j] for j in ind],aliens=aliens))
    results.append(dict(ids=ids,axes=row))
out=dict(sha=h,packets=results)
Path('packet_external_lines_result.json').write_text(json.dumps(out,indent=2)+'\n')
for x in results:print(x)
