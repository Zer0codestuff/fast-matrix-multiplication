#!/usr/bin/env python3
"""Check minimal catalytic constructions by labeled exact transport."""
from collections import Counter
from itertools import product
from math import isqrt
import json
from catalyst import factorized_check


def prime(n):
    return n>=2 and not any(n%d==0 for d in range(2,isqrt(n)+1))


def first(p,m):
    r=[]
    for c in range(2,p):
        if pow(c,m,p)!=1:continue
        if all(pow(c,j,p)!=1 for j in range(1,m)):
            r.append(c)
    return r[0] if r else None


def schedule(p,c,m,materialize):
    w=[pow(c,h,p)for h in range(m)]
    assert len(set(w))==m and pow(c,m,p)==1
    q=max(p,(c-1)*sum(w[1:]));b=p*q+c;s=b-1
    # Row (h,j) is source catalyst h and one of p original source calls.
    # Cols 0..m-1 denote width-one copies after grouping p copies each;
    # next m denote large targets after grouping s individually labeled copies.
    E=[[0]*(2*m)for h in range(m)for j in range(p)]
    for h in range(m):
        for j in range(p):
            row=E[h*p+j];row[(h+1)%m]=1
            if h:row[m+h]=q
    for h in range(1,m):E[0][m+h]=c-1
    allw=w+[p*a for a in w]
    A=[]
    for k,row in enumerate(E):
        gap=b*w[k//p]-sum(x*d for x,d in zip(row,allw))
        assert gap>=0 and gap%p==0
        row[m]=gap//p
        assert sum(x*d for x,d in zip(row,allw))==b*w[k//p]
        A.append(row)
    assert [sum(row[j]for row in A)for j in range(2*m)]==[p]*m+[s]*m
    out=dict(period=m,prime=p,residue=c,b=b,catalyst_widths=w,
            rows_checked=m*p,grouped_slots_checked=sum(sum(row)for row in A))
    if materialize:
        S=[(b,b)]*p;T=[(b,1)]*p+[(b,p)]*s;C=[(1,h)for h in w]
        ids=[]
        for j in range(2*m):
            if j<m:ids.append([i*m+j for i in range(p)])
            else:ids.append([i*m+j-m for i in range(p,p+s)])
        M=[]
        for i in range(p):
            for h in range(m):
                row=[0]*(len(T)*m)
                for j,n in enumerate(A[h*p+i]):
                    for _ in range(n):row[ids[j].pop()]=1
                M.append(row)
        assert not any(ids)
        out["literal_coefficients"]=factorized_check(S,T,C,M)
    return out


def run():
    scans=0;rows=0
    for p in (q for q in range(3,100)if prime(q)):
        for m in range(2,p):
            if (p-1)%m:continue
            c=first(p,m)
            assert c is not None
            # Every starting residue has exactly m distinct successors.
            for x in range(1,p):
                assert len({x*pow(c,j,p)%p for j in range(m)})==m
            ans=schedule(p,c,m,False);scans+=1;rows+=ans["rows_checked"]
    return dict(catalyst_summands_exactly_equal_to_period=True,
                examples=[schedule(3,2,2,True),schedule(7,2,3,False),
                          schedule(5,2,4,False),schedule(11,3,5,False)],
                modular_construction_instances=scans,grouped_schedules_rows_checked=rows)
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
