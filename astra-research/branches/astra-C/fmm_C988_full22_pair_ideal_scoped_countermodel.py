#!/usr/bin/env python3
"""All-degree maximal prolongation control for one width-six pair model."""
from itertools import combinations_with_replacement as cwr,product
from functools import lru_cache

AB=((3,1),(3,1))+((0,0),)*4
AC=((0,0),)*5+((7,7),)
BC=(2,5,2,5)
Acore=(0,2);Bcore=(6,7);Ccore=(5,11)   # A 2*u+v, B 6*j+w, C 6*k+z
def setone(A,x,y):
    i=A.index(x)
    return tuple(sorted(A[:i]+(y,)+A[i+1:]))
@lru_cache(None)
def neighbors(X):
    A,B,C=X
    nxt=set()
    for a,b in product(set(A),set(B)):
        u,v=divmod(a,2);j,w=divmod(b,6)
        g=AB[w][u]
        if v!=j:
            if not (g&(1 if v<j else 4)):return False,()
        elif not g&2:
            nxt.add((setone(A,a,2*u+1-v),setone(B,b,6*(1-j)+w),C))
    for a,c in product(set(A),set(C)):
        u,v=divmod(a,2);k,z=divmod(c,6)
        g=AC[z][v]
        if u!=k:
            if not (g&(1 if u<k else 4)):return False,()
        elif not g&2:
            nxt.add((setone(A,a,2*(1-u)+v),B,setone(C,c,6*(1-k)+z)))
    for b,c in product(set(B),set(C)):
        j,w=divmod(b,6);k,z=divmod(c,6)
        if w!=z:
            if not (z==5 and w<BC[2*j+k]):return False,()
        else:
            for v in range(6):
                if v!=w:nxt.add((A,setone(B,b,6*j+v),setone(C,c,6*k+v)))
    return True,tuple(nxt)

def hilbert_at_least(deg,H=18,limit=400000):
    D,E,F=deg
    proc=0;good=set();bad=set();count=0;cache_rep=[]
    for core in (True,False):
        coords=(Acore,Bcore,Ccore) if core else (range(4),range(12),range(12))
        for x in product(*(cwr(P,d) for P,d in zip(coords,deg))):
            if x in good or x in bad:continue
            seen={x};stack=[x];valid=True
            while stack:
                y=stack.pop()
                if y in bad:valid=False;break
                ok,nxt=neighbors(y)
                proc+=1
                if proc>=limit:return ('BUDGET',count,proc)
                if not ok:valid=False;break
                for z in nxt:
                    if z not in seen:seen.add(z);stack.append(z)
            if valid:
                good.update(seen);count+=1;cache_rep.append(x)
            else:bad.update(seen)
            if count>=H:return ('PASS',count,proc)
    return ('FAIL',count,proc)

degrees=[]
for a,b,c in product(range(8),repeat=3):
    if (a>0)+(b>0)+(c>0)<2:continue
    if (a+1)*(b+1)*(c+1)>=18:continue
    degrees.append((a,b,c))
total=0
for d in degrees:
    ans=hilbert_at_least(d)
    total+=ans[2]
    print(d,ans,flush=True)
    assert ans[0]=='PASS'
    neighbors.cache_clear()
print("PASS all multiweights of pair-generated ideal maximal Hilbert ≥18",
      "finite controls",len(degrees),"literal orbit visit",total,
      "other degrees use product Acore×Bcore×Ccore")
