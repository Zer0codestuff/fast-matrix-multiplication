#!/usr/bin/env python3
from collections import Counter
import itertools,json,random,math

def contour(p):
    c=2*p+1
    I=list(itertools.combinations(range(c),p))
    J=list(itertools.combinations(range(c),p+1))
    row={s:j for j,s in enumerate(J)}
    return I,J,row

def bitrank(rows):
    B={}
    for v in rows:
        while v:
            a=v.bit_length()-1
            if a not in B: B[a]=v;break
            v^=B[a]
    return len(B)

def rankp(rows,q):
    B={}
    for row in rows:
        c=list(row)
        for k in range(len(c)):
            x=c[k]
            if not x:continue
            if k not in B:
                B[k]=[v*pow(x,-1,q)%q for v in c];break
            c=[(v-x*w)%q for v,w in zip(c,B[k])]
    return len(B)

def columns(p,blocks,q):
    I,J,row=contour(p);m=len(blocks[0])
    rows=[[0]*(len(I)*m) for _ in range(len(J)*m)]
    for k,i in enumerate(I):
        for a,b in enumerate(blocks):
            if a in i: continue
            j=row[tuple(sorted(i+(a,)))]
            sign=(-1)**sum(x<a for x in i)
            for x in range(m):
                for y in range(m):
                    rows[j*m+x][k*m+y]=sign*b[x][y]%q
    return rows

def koszul_rank(p,blocks,q):
    C=columns(p,blocks,q)
    return bitrank([sum(v<<j for j,v in enumerate(row)) for row in C]) if q==2 else rankp(C,q)

def transpose(A):
    return [list(z) for z in zip(*A)]

# Independently check the complement pairing's sign on all exterior basis entries.
sign_cases=0
for p in range(1,7):
    I,J,row=contour(p);c=2*p+1
    even=Counter();odd=Counter()
    for i in I:
        for a in range(c):
            if a in i:continue
            j=tuple(sorted(i+(a,)))
            even[i]+=1;odd[j]+=1
            u=tuple(x for x in range(c) if x not in j)
            seq=u+(a,)+i
            sr=sum(seq[s]>seq[t] for s in range(c) for t in range(s+1,c))
            seq=i+(a,)+u
            sc=sum(seq[s]>seq[t] for s in range(c) for t in range(s+1,c))
            assert (sr-sc)%2==p%2
            sign_cases+=1
    assert all(v==p+1 for v in even.values()) and all(v==p+1 for v in odd.values())

rng=random.Random(264)
fixtures=[]
for q,p,m,rep in [(2,1,3,200),(2,2,4,300),(2,3,6,350),(3,2,4,300),(3,3,5,300),(5,2,3,300)]:
    want=math.comb(2*p+1,p)*m
    best=0
    for attempt in range(1,rep+1):
        blocks=[[[rng.randrange(q) for _ in range(m)] for _ in range(m)] for _ in range(2*p+1)]
        got=koszul_rank(p,blocks,q)
        best=max(best,got)
        if got==want: break
    assert best==want,(q,p,m,best,want)
    assert koszul_rank(p,list(map(transpose,blocks)),q)==want
    fixtures.append(dict(q=q,p=p,m=m,attempt=attempt,rank=want))
print(json.dumps(dict(status='PASS',complement_signed_cases=sign_cases,explicit_full_rank_blowups=fixtures),indent=2))
