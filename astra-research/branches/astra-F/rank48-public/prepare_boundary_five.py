#!/usr/bin/env python3
"""Input to the exact 5-term boundary quotient scanner."""
from core_boundary_rank_cost import *
import sys
n=sys.argv[1];m=int(sys.argv[2])
D0=json.loads((D/(n+'_core_boundary.json')).read_text());C=D0['core_terms'];R=D0['cross_boundary_records'][m]
A=json.loads((D/(n+'_boundary_affine_rank_histogram.json')).read_text())[m]
J=[mat(w(t[1-m]),w(t[2])) for t in C];Q=BinaryQuotient.build(J,48,0)
T=list(map(lambda x:Q.project(int(x,16)),R['target_rows']));T.append(T[0]^T[1])
S={}
for a,b in itertools.product(range(1,64),range(1,256)):
    p=Q.project(mat(a,b))
    if p:S.setdefault(p,(a,b))
special=[i for i,H in enumerate(A) if min(map(int,H))==4];assert len(special)==1
# 'special' is the contraction not reading the singleton type, so the two
# remaining contractions each see singleton + a pair.
print(len(S),special[0],*T)
for k,(a,b) in S.items():print(k,a,b)
