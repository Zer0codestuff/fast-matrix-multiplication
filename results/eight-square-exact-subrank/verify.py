#!/usr/bin/env python3
"""Exact integer coefficient controls; the general upper bound is in README.md."""
from itertools import product
import json

LOWER = (
    (1,0,0,0,5,7,4,0), (0,1,0,0,8,6,0,4),
    (0,0,1,0,3,0,6,7), (0,0,0,1,0,3,8,5),
    (6,7,4,0,2,0,0,0), (8,5,0,4,0,2,0,0),
    (3,0,5,7,0,0,2,0), (0,3,8,6,0,0,0,2),
)

def cap(*s):
    return min((b*j*(j+1)+c*(a+1-j)*(a-j))//(a+1)
               for a,b,c in (s,s[1:]+s[:1],s[2:]+s[:2])
               for j in range(a+1))

def tr(x,y,z):
    return int(x[1]==y[0] and y[1]==z[0] and z[1]==x[0])

def lower():
    labels=[(a,b,c-1) for a,row in enumerate(LOWER)
            for b,c in enumerate(row) if c]
    assert len(labels)==32
    for i,j,k in product(range(len(labels)),repeat=3):
        a,b,_=labels[i]
        _,p,c=labels[j]
        d,_,q=labels[k]
        assert tr((a,b),(p,c),(q,d))==int(i==j==k)
    return len(labels)**3

def gauge():
    records=[]
    for s in product(range(3),repeat=3):
        # Each canonical diagonal Lambda kills its last s coordinates.
        # For every matrix-unit gauge M, record both resulting blocks.
        rank_claims=[]
        for i in range(3):
            sa,sb=s[i],s[(i+1)%3]
            cols=[]
            for a,b in product(range(2),repeat=2):
                column=[0]*8
                if b<2-sb: column[2*a+b]=1
                if a<2-sa: column[4+2*a+b]=-1
                cols.append(column)
            # Nonzero columns have disjoint supports, with signed unit entries.
            pivot_sets=[{j for j,x in enumerate(c) if x} for c in cols if any(c)]
            assert all(not (x&y) for i,x in enumerate(pivot_sets) for y in pivot_sets[:i])
            assert len(pivot_sets)==4-sa*sb
            rank_claims.append(len(pivot_sets))
        live=[w for w in product(range(2),repeat=3)
              if all(not (w[i-1]==1 and w[i]==0 and s[i]==2) for i in range(3))]
        cost=24-sum(rank_claims) if s.count(2)<=1 else 4*len(live)
        assert cost<18
        records.append([s,rank_claims,len(live),cost])
    return records

def mixed(b, g, h, overlap):
    # A'=7, B'=b, T_C={3,...,7}, C2={0,1,2}.
    C1={0,1,3} if overlap else {0,1,2}
    T=set(range(3,8))
    X=[(a,j) for a,j in product(range(7),range(b)) if not (a>=h and j<g)]
    Y=[(j,c) for j,c in product(range(b),range(8))
       if c not in C1&T and (c not in T or j<g)]
    Z=[(c,a) for c,a in product(range(8),range(7)) if a>=h or c in C1]
    count=nonzero=0
    for x,y,z in product(X,Y,Z):
        t=tr(x,y,z)
        assert t==int(y[1]<3 and z[0]<3)*t
        count+=1
        nonzero+=t
    return dict(B=b,g=g,hyperplane_packet_dimension=h,intersection=overlap,
                ordered_coefficients=count,nonzero=nonzero)

def main():
    table=[[cap(d,8,t) for d in range(1,9)] for t in (6,7)]
    assert table==[[6,9,13,16,20,24,25,27],[7,10,14,18,22,25,29,32]]
    other=[cap(*s) for s in [(2,8,5),(3,8,5),(4,8,8),(7,6,3),(7,7,3)]]
    assert other==[8,11,19,12,14]
    no_line=[[r,21+r,[10,14,19,23][r]] for r in range(4)]
    assert all(low>up for _,low,up in no_line)
    print(json.dumps(dict(lower_ordered_coefficients=lower(),caps=table,
                          other_caps=other,no_line_contradictions=no_line,
                          cyclic=gauge(),
                          mixed=[mixed(b,g,h,k) for b,g,h in ((6,1,4),(6,1,5),(7,2,5))
                                 for k in (0,1)]),sort_keys=True,indent=2))

if __name__=='__main__':
    main()
