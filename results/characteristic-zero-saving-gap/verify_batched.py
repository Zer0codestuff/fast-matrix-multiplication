#!/usr/bin/env python3
"""Hermetic exact 4-square replay of the batched integer stencil."""
from collections import defaultdict
from functools import reduce
from itertools import product
from math import comb, gcd
import json


def unit(i, w=1):
    return {i:w} if w else {}


def plus(a,b,z=1):
    c=dict(a)
    for k,v in b.items():
        c[k]=c.get(k,0)+z*v
    return {k:v for k,v in c.items() if v}


def add(*vs):
    return reduce(plus,vs,{})


def mul(v,k):
    return {j:a*k for j,a in v.items() if a*k}


def cum(out,term,w=1):
    for (i,a),(j,b),(k,c) in product(*(x.items() for x in term)):
        out[i,j,k]+=w*a*b*c


def val(tape):
    out=defaultdict(int)
    for t in tape:
        assert all(t)
        cum(out,t)
    return {k:v for k,v in out.items() if v}


def stock2():
    a,b,c,d=[unit(k) for k in range(4)]
    return [
        (add(a,d),add(a,d),add(a,d)),
        (add(c,d),a,plus(c,d,-1)),
        (a,plus(b,d,-1),add(b,d)),
        (d,plus(c,a,-1),add(a,c)),
        (add(a,b),d,plus(b,a,-1)),
        (plus(c,a,-1),add(a,b),d),
        (plus(b,d,-1),add(c,d),a),
    ]


def outer(a,b):
    return {(2*(i//2)+j//2)*4+(2*(i%2)+j%2):v*w
            for i,v in a.items() for j,w in b.items()}


def pure(v,start,length):
    v=tuple(v.get(i,0) for i in range(start,start+length))
    a=reduce(gcd,v,0)
    if not a:
        return None
    s=1 if next(x for x in v if x)>0 else -1
    return tuple(s*x//a for x in v)



from functools import lru_cache


def interpolation_value(vectors,x):
    out={}
    row=list(vectors)
    for d in range(len(vectors)):
        out=plus(out,row[0],comb(x,d) if x>=d else 0)
        row=[plus(b,a,-1) for a,b in zip(row,row[1:])]
    return out


@lru_cache(None)
def stencil_weights(b,M):
    degree=3*(b+M-1)
    X=list(range(b,b+degree+1))
    weights=[]
    for i,x in enumerate(X):
        denom=1
        for j,z in enumerate(X):
            if i!=j:
                denom*=x-z
        w=0
        for y in range(b):
            numer=1
            for j,z in enumerate(X):
                if i!=j:
                    numer*=y-z
            assert numer%denom==0
            w+=numer//denom
        assert w
        weights.append(w)
    assert all(sum(w*x**d for w,x in zip(weights,X))==sum(y**d for y in range(b))
               for d in range(degree+1))
    return tuple(zip(X,weights))


def rectify_batch(M):
    n=16
    main=[tuple(outer(x,y) for x,y in zip(a,b)) for a,b in product(stock2(),repeat=2)]
    core=[(unit(i),unit(i),unit(i)) for i in range(6)]
    A=6
    B=A+M
    S=tuple(range(B,B+2*M+1))
    assert max(S)<n
    T={(4*i+j,4*j+k,4*i+k):1 for i,j,k in product(range(4),repeat=3)}
    assert val(main)==T
    un=main+[(mul(x,-1),y,z) for x,y,z in core]
    assert val(un+core)==T
    new=[]
    errors=[defaultdict(int) for _ in range(3)]
    for t, old in enumerate(un,1):
        v={A+i:t**i for i in range(M)}
        newt=tuple(add({i:c for i,c in x.items() if i not in v and i not in S},v) for x in old)
        for k in range(3):
            e=plus(newt[k],old[k],-1)
            assert set(e)<=set(v)|set(S)
            tau=tuple(old[i] if i<k else e if i==k else newt[i] for i in range(3))
            cum(errors[k],tau,-1)
        new.append(newt)

    groups=[]
    for k,err in enumerate(errors):
        i,j=[l for l in range(3) if l!=k]
        fibers=defaultdict(dict)
        ordinary=defaultdict(list)
        for w,c in err.items():
            if not c:
                continue
            h,x,y=w[k],w[i],w[j]
            if x not in S and y not in S:
                fibers[h,0,x][y]=c
            elif x in S and y not in S:
                fibers[h,1,x][y]=c
            elif x not in S and y in S:
                fibers[h,2,y][x]=c
            else:
                fibers[h,3,(x,y)][0]=c
        for (h,t,z),r in fibers.items():
            slot=[None]*3
            slot[k]=unit(h)
            if t in (0,1):
                slot[i],slot[j]=unit(z),r
            elif t==2:
                slot[i],slot[j]=r,unit(z)
            else:
                x,y=z
                slot[i],slot[j]=unit(x,r[0]),unit(y)
            assert all(len(set(a)&set(S))<=1 for a in slot)
            if t==0:
                assert not set(slot[i])&set(S) and not set(slot[j])&set(S)
                ordinary[h].append(tuple(slot))
            else:
                groups.append([tuple(slot)])
        for rows in ordinary.values():
            groups.extend(rows[i:i+M] for i in range(0,len(rows),M))

    assert val(new+[slot for group in groups for slot in group]+core)==T
    addr=100
    extras=0; native=0
    initialized_ranks=defaultdict(int)
    for group in groups:
        b=len(group)
        schedule=stencil_weights(b,M)
        local=[]
        roots=list(zip(*group))
        for x,w in schedule:
            native_product=1
            for j in range(b):
                native_product *= x-j
            u=addr+x
            shell={s:native_product*sum((z*u)**i for i in range(M)) for z,s in enumerate(S,1)}
            slots=[]
            for literal in roots:
                offset=interpolation_value(literal,x)
                assert len(set(offset)&set(S))<=1
                slots.append(add(offset,shell))
            local.append((mul(slots[0],w),slots[1],slots[2]))
        assert val(local)==val(group)
        new.extend(local)
        addr+=schedule[-1][0]+1
        extras+=len(local)
        native+=b
        initialized_ranks[b]+=1
    assert val(new+core)==T
    for k in range(3):
        rays=[pure(t[k],6,n-6) for t in new]
        assert None not in rays and len(set(rays))==len(rays)
    return {'side':4,'spark_parameter':M,'ordered_brent_positions':n**3,
            'proof_verified_anchor_counts':native,'groups_by_native_size':dict(initialized_ranks),
            'batched_interpolation_slots':extras,
            'unbatched_interpolation_slots':native*(3*M+1),
            'distinct_rays_per_mode':len(new)}


print(json.dumps([rectify_batch(M) for M in (2,3)],sort_keys=True,indent=2))
