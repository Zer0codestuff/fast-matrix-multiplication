"""Enumerate exact rank-one dyads and all productive one-dimensional span extensions."""
from collections import defaultdict, Counter
from pathlib import Path
import argparse, itertools, json, time
from binary425_D114_pair_span_exact_hyperplanes import *
def many(a,m):return [a<<i for i in range(m)]
def cosets(T):
    A=[pair(t[0],t[1],10)for t in T];S=cols_with_reps(A);SB=canon_basis(A)
    assert len(S)==33
    U=defaultdict(list)
    table=[[rem(SB,1<<(i*10+j)) for j in range(10)]for i in range(8)]
    aa=0;line=[0]*10
    for v in range(1,256):
        c=(v&-v).bit_length()-1;aa^=1<<c;line=[x^y for x,y in zip(line,table[c])]
        for b,z in enumerate(powers(line)[1:],1):U[z].append((aa,b))
    assert sum(map(len,U.values()))==255*1023
    basis={z:k for k,z in enumerate(A)}
    X=physical_slices(2,0,1);Xs=[rep(S,t) for t in X]
    assert all(x is not None for x in Xs)
    # Store only productive cosets: at least two outside dyads, with a pair difference that is rank two.
    # Otherwise, for any codim2 intersection inside S, pair differences of all included outside dyads
    # are themselves rank-one dyads already in that intersection, so they cannot increase its span.
    R=[];ons=U.pop(0)
    rank1inside=[rep(S,pair(a,b,10))for a,b in ons]
    for q,R0 in U.items():
        if len(R0)<2 or len({a for a,b in R0})<2 or len({b for a,b in R0})<2:continue
        r1=any(a!=x and b!=y for (a,b),(x,y) in itertools.combinations(R0,2))
        if not r1:continue
        v=pair(*R0[0],10)
        D0=[]
        for a,b in R0:
            z=rep(S,v^pair(a,b,10));assert z is not None
            D0.append((a,b,z))
        R.append({'pivot':[hex(q),*R0[0]],'rows':D0})
    return {'distinct_cosets':len(U),'histogram':dict(Counter(map(len,U.values()))),'inside':ons,'inside_coords':rank1inside,'target_coords':Xs,'state_basis':A,'productive_cosets':R}
def main():
    a,b=map(Path,__import__('sys').argv[1:]);J=json.loads(a.read_bytes());R=[]
    for i,rec in enumerate(J['pool']):
        T=[tuple(t)for t in rec['terms']];assert calc(T)==target
        t=time.time();r=cosets(T)
        print(i, 'inside',len(r['inside']), 'productive',len(r['productive_cosets']), 'productive histogram',dict(Counter(len(x['rows'])for x in r['productive_cosets'])),time.time()-t,flush=True)
        R.append(r)
        b.write_text(json.dumps({'shape':[4,2,5],'pool':R},indent=2)+'\n')
if __name__=='__main__':main()
