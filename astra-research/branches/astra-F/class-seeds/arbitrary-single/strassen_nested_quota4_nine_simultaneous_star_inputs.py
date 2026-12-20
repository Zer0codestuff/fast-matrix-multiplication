#!/usr/bin/env python3
import json
from collections import defaultdict
P='strassen_nested_quota4_nine_general_star_covariances_m0'
T='strassen_nested_quota4_nine_general_star_tiles_m0'
def list_rows(path):
 return [list(map(int,l.split())) for l in open(path)]
M={tuple(r[:5]):set(r[5:]) for r in list_rows(P+'.txt')}
U=defaultdict(set)
for (i,g,h,k,c),q in M.items():
 U[i,g,h,k].update(u&((1<<32)-1) for u in q)
A={tuple(r[:4]):r[4:] for r in list_rows(T+'.txt')}
assert len(A)==5880 and {k for k,q in U.items() if q}==A.keys()
assert all(set(A[t])<=q and len(set(A[t]))==len(A[t]) for t,q in U.items() if q)
assert sum(map(len,U.values()))==226620 and sum(map(len,A.values()))==220956
assert 'incomplete 0' in open(T+'.log').read()
D=list_rows(P+'.in');n,=D[0]
for row in D[:n+1]: print(*row)
I={tuple(r[:5]):r for r in D[n+1:]};assert I.keys()==M.keys() and len(I)==len(D)-n-1
for t in I:
 q=A.get(t[:4],[])
 print(*I[t],len(q),*q)
