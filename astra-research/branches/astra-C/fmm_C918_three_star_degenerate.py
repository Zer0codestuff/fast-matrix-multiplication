from collections import Counter
from itertools import product
from random import Random

WIRE={(1,2):0,(1,3):1,(2,3):2}
CYCLIC=(((1,2),(1,3)),((2,3),(1,2)),((1,3),(2,3)))
TRANSITIVE=(((1,2),(1,3)),((1,2),(2,3)),((1,3),(2,3)))

def role(layout):
    out=[]
    for i,(g,w) in enumerate(layout,1):
        (v,)=set(g)&set(w);(e,)=set(g)-{v};(p,)=set(w)-{v}
        assert v==i
        out.append((v-1,e-1,p-1))
    return out

def raw_site_keys(q,rr,x,y,a):
    keys=[[],[],[]]
    for j,(v,e,p) in enumerate(rr):
        b=(y[j]-a[j]*x[j])%q
        keys[v].append((a[j],b))
        keys[e].append((a[j],b,x[j],y[j]))
        keys[p].append((x[j],y[j]))
    return tuple(tuple(m) for m in keys)

def weights(x,s):
    a,b,c=x
    return (b*b+2*b*c-2*s*b+s*s,c*c+2*a*c-2*s*c,a*a+2*a*b-2*s*a)

def run(q,layout):
    rr=role(layout)
    ctx=tuple(product(range(q),repeat=3))
    cc=Counter(map(sum,ctx));s,nx=max(cc.items(),key=lambda z:z[1])
    good=tuple(x for x in ctx if sum(x)==s)
    assert len(good)==nx and 3*nx>=q*q
    ghost_terms=0;bad=0;owners=[{}, {}, {}]
    for x in ctx:
        exact=sum(weights(x,s))
        assert exact==(sum(x)-s)**2 and (exact==0)==(x in good)
    for x in good:
        for y in ctx:
            center=(x,y)
            local=[set(),set(),set()]
            for a in ctx:
                keys=raw_site_keys(q,rr,x,y,a)
                for i,key in enumerate(keys):
                    assert key not in owners[i] or owners[i][key]==center
                    owners[i][key]=center;local[i].add(key)
            for i,keyset in enumerate(local):
                assert len(keyset)==q**(1+sum(e==i for v,e,p in rr))
    for x in ctx:
        if sum(x)==s:continue
        for y,a in (product(ctx,repeat=2) if q<=3 else
                    ((z,tuple((x[i]+z[i])%q for i in range(3))) for z in ctx)):
            keys=raw_site_keys(q,rr,x,y,a)
            ids=tuple(owners[i].get(key) for i,key in enumerate(keys))
            if all(id is not None for id in ids):
                assert len(set(ids))>1
                ghost_terms+=1
    graph=Counter(WIRE[g] for g,w in layout);data=Counter(WIRE[w] for g,w in layout)
    w=2;sizes=tuple(q**graph[i]*w**data[i] for i in range(3))
    N=nx*q**3
    assert sizes[0]*sizes[1]*sizes[2]==q**3*w**3
    print(f"q={q} layout={'cyclic' if layout==CYCLIC else 'transitive'} blocks={N}, wires={sizes}, local vars={tuple(len(u) for u in owners)}, surviving including lanes={N*q**3*w**3}, checked ghost terms={ghost_terms}")
for q in (2,3,5):
    run(q,CYCLIC);run(q,TRANSITIVE)
