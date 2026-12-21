#!/usr/bin/env python3
"""Exact integer stencil and observer shear checks."""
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


def rectify(n,M):
    assert n==16 and M in (2,3)
    main=[tuple(outer(x,y) for x,y in zip(a,b)) for a,b in product(stock2(),repeat=2)]
    core=[(unit(i),unit(i),unit(i)) for i in range(6)]
    A=6
    B=A+M
    S=tuple(range(B,B+2*M+1))
    assert max(S)<n
    T={(4*i+j,4*j+k,4*i+k):1 for i,j,k in product(range(4),repeat=3)}
    assert val(main)==T
    un=main+[(mul(x,-1),y,z) for x,y,z in core]
    assert all(val(un+core).get(k,0)==T.get(k,0) for k in product(range(n),repeat=3))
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

    patches=[]
    for k,err in enumerate(errors):
        i,j=[l for l in range(3) if l!=k]
        fibers=defaultdict(dict)
        for w,c in err.items():
            if not c:
                continue
            h,x,y=w[k],w[i],w[j]
            if y not in S:
                fibers[h,0,x][y]=c
            elif x not in S:
                fibers[h,1,y][x]=c
            else:
                fibers[h,2,(x,y)][0]=c
        for (h,t,z),r in fibers.items():
            slot=[None]*3
            slot[k]=unit(h)
            if t==0:
                slot[i],slot[j]=unit(z),r
            elif t==1:
                slot[i],slot[j]=r,unit(z)
            else:
                x,y=z
                slot[i],slot[j]=unit(x,r[0]),unit(y)
            assert all(len(set(a)&set(S))<=1 for a in slot)
            patches.append(tuple(slot))
    assert val(new+patches+core)==T
    L=3*M+1
    start=100
    nterms=0
    for j,root in enumerate(patches):
        u=start+j*(L+1)
        for x in range(1,L+1):
            v={s:x*sum((z*(u+x))**i for i in range(M)) for z,s in enumerate(S,1)}
            t=tuple(add(a,v) for a in root)
            w=comb(L,x)*(-1 if x%2==0 else 1)
            new.append((mul(t[0],w),t[1],t[2]))
            nterms+=1
    assert val(new+core)==T
    for k in range(3):
        rays=[pure(t[k],6,n-6) for t in new]
        assert None not in rays and len(set(rays))==len(rays)
    return {'side':4,'spark_parameter':M,'core_dimensions':[6,6,6],
            'all_brent_positions':n**3,'unshifted_seed_slots':len(main),
            'coordinate_corrections':len(patches),'interpolation_slots':nterms,
            'exact_distinct_rays_each_mode':len(new)}


def observer():
    a=unit(0); P=[unit(j) for j in range(1,4)]
    d=unit(1); B=add(unit(0),unit(2)); e=unit(0); c=add(unit(1),unit(2))
    total=0; coeff=0; merges=0
    for hs in [(2,-3,1),(-17,0,-9),(0,23,1024)]:
        H=add(*(mul(x,h) for x,h in zip(P,hs)))
        for sign,mask in product((1,-1),range(8)):
            D=[mul(d,sign*h) if mask&(1<<i) and h else add(mul(d,sign*h),unit(3+i))
               for i,h in enumerate(hs)]
            start=tuple([(add(a,H),B,e),(a,d,c)]+[(P[i],D[i],e) for i in range(3)])
            before=val(start)
            cur=list(start)
            for i,h in enumerate(hs):
                if h:
                    cur[0]=(plus(cur[0][0],P[i],-h),B,e)
                    cur[2+i]=(P[i],plus(D[i],B,h),e)
                    assert val(cur)==before
                    total+=1
            BN=plus(B,d,sign)
            cur[0]=(a,BN,e)
            cur[1]=(a,d,plus(c,e,-sign))
            assert val(cur)==before
            total+=1
            for i,h in enumerate(hs):
                if not h:
                    continue
                cur[0]=(plus(cur[0][0],P[i],h),BN,e)
                left=plus(cur[2+i][1],BN,-h)
                if not left:
                    assert cur[2+i][1]==mul(BN,h)
                    cur[2+i]=None
                    merges+=1
                else:
                    cur[2+i]=(P[i],left,e)
                assert val([o for o in cur if o])==before
                total+=1
            assert cur[0][0]==add(a,H)
    return {'exact_local_equalities':total,'zero_row_two_product_merges':merges,
            'coordinate_box': [4,6,3], 'ordered_positions_including_zeros':total*4*6*3}


print(json.dumps({'ordinary':[rectify(16,M) for M in (2,3)],
                  'observer':observer()},sort_keys=True,indent=2))
