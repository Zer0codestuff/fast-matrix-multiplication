"""Portable exact C6 arithmetic and affine edge decomposition replay."""
from itertools import product
from collections import Counter
import json

# a,b,c,d,e,f are row-ordered left; u,v,w,x,y,z are column-ordered right.
# Each output is a signed sum of these ordered products.
L=((1,0,0,0,0,0),(0,1,0,0,-1,-1),(1,1,0,0,-1,-1),
   (0,1,0,0,0,0),(0,0,1,0,0,0),(0,0,0,1,0,0),
   (0,0,0,0,-1,-1),(0,0,0,1,1,1),(0,0,1,1,1,1),
   (0,0,0,1,0,1),(0,1,0,0,0,-1))
R=((1,0,-1,0,0,0),(1,0,0,-1,0,0),(1,0,0,0,0,0),
   (0,1,0,-1,0,0),(0,0,1,0,-1,0),(0,0,0,1,0,-1),
   (0,0,0,1,0,0),(0,0,0,1,-1,0),(0,0,0,0,1,0),
   (0,0,0,0,-1,1),(1,-1,0,0,0,0))
O=((0,-1,1,1,0,0,-1,0,0,0,0),(-1,-1,1,0,0,0,-1,0,0,0,0),
   (0,0,0,0,1,0,1,1,1,0,0),(0,0,0,0,0,-1,1,1,1,0,0),
   (0,0,0,0,0,1,-1,-1,0,1,0),(0,-1,0,1,0,0,-1,0,0,0,1))
qout=tuple((a,(a+e)%3) for a in range(3) for e in range(2))
for a,b,c in product(range(6),repeat=3):
    i,j=qout[c]
    expected=int(a//2==i and b//2==j and a%2==b%2)
    assert sum(L[h][a]*R[h][b]*O[c][h] for h in range(11))==expected

def vec_add(a,b):return tuple(x+y for x,y in zip(a,b))
def mat_add(xs,cs):
    return tuple(sum(c*x[i] for x,c in zip(xs,cs)) for i in range(4))
def multiply(a,b):
    return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2))
                 for i in range(2) for j in range(2))
for seed in range(1,4):
    aa=[tuple((seed+i*3+j*j)%9-4 for j in range(4)) for i in range(6)]
    bb=[tuple((seed+i*i+j*3)%11-5 for j in range(4)) for i in range(6)]
    values=[multiply(mat_add(aa,A),mat_add(bb,B)) for A,B in zip(L,R)]
    for c,(i,j) in enumerate(qout):
        target=vec_add(multiply(aa[2*i],bb[2*j]),multiply(aa[2*i+1],bb[2*j+1]))
        assert mat_add(values,O[c])==target

def fdigits(n,h):return tuple(n//3**j%3 for j in range(h))
def pack(d):return sum(x*3**i for i,x in enumerate(d))
def affine(h):
    # Moduli x^2+1 and x^3-x-1 have no roots in F3.
    q=3**h
    mod={1:(0,),2:(1,0),3:(2,2,0)}[h]
    digs=[fdigits(i,h) for i in range(q)]
    add=lambda a,b:pack((x+y)%3 for x,y in zip(digs[a],digs[b]))
    sub=lambda a,b:pack((x-y)%3 for x,y in zip(digs[a],digs[b]))
    def mul(a,b):
        aa,bb=digs[a],digs[b]
        t=[0]*(2*h-1)
        for i,j in product(range(h),repeat=2):t[i+j]+=aa[i]*bb[j]
        for j in range(2*h-2,h-1,-1):
            for i in range(h):t[j-h+i]-=t[j]*mod[i]
        return pack(z%3 for z in t[:h])
    # Verify both the incidence geometry and every emitted cycle.
    prod=[[mul(a,b) for b in range(q)] for a in range(q)]
    assert all(len(set(prod[a]))==q for a in range(1,q))
    edges=set()
    counts=[]
    for j in range(h):
        d=3**j
        count=0
        for a,x in product(range(q),repeat=2):
            if digs[a][j]!=0 or digs[x][j]!=0:continue
            if any(digs[x][i]!=(digs[a][i]+2)%3 for i in range(j)):continue
            al=[add(a,t*d) for t in range(3)]
            xl=[add(x,t*d) for t in range(3)]
            for y0 in range(q):
                yl=[y0]
                for i in range(3):yl.append(add(yl[-1],prod[al[i]][d]))
                assert yl[3]==y0
                bl=[sub(yl[i],prod[al[i]][xl[i]]) for i in range(3)]
                for i,e in qout:
                    j1=(i+e)%3
                    assert add(prod[al[i]][xl[j1]],bl[i])==yl[j1]
                    key=(al[i],bl[i],xl[j1])
                    assert key not in edges
                    edges.add(key)
                count+=1
        counts.append(count)
    rem=[(a,b,x) for a,b,x in product(range(q),repeat=3) if (a,b,x) not in edges]
    assert len(rem)==q*q
    assert len({(a,b) for a,b,x in rem})==q*q
    assert len({(x,add(prod[a][x],b)) for a,b,x in rem})==q*q
    assert sum(counts)==(q**3-q*q)//6
    expect3=sum(counts)*11 + len(rem)*2
    assert expect3==2*q**3-(q**3-q*q)//6
    return dict(q=q,edges=q**3,cycles_per_step=counts,matching=len(rem),products_for_width_two=expect3)

print(json.dumps(dict(brent=6**3,products=11,noncommuting_block_trials=3,
                      affine_cases=[affine(h) for h in range(1,4)]),sort_keys=True))
