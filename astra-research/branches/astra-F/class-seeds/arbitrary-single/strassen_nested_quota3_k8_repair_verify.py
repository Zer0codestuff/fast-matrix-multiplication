#!/usr/bin/env python3
"""Independent footprint keys and exact completion flags for all new skew-line k8 rows."""
import json,re
from collections import Counter
from pathlib import Path
from strassen_nested_quota3_nine_code_utility import rank,bits,xor
from itertools import product,combinations
base='strassen_nested_quota3_corrected_geometry_d5_s9_b4-4_m0'
native=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')]
F=[t[2] for t in native[:7]]
G=[set(l[2::3]) for l in native[8:]]
def dy(a,b):return xor(a<<(4*j) for j in bits(b))
def read(p):return [list(map(int,l.split())) for l in open(base+p)]
J={tuple(l[:7]):l[7] for l in read('.txt')};assert len(J)==12 and sum(J.values())==2052
H=json.load(open('strassen_nested_quota3_eight_geometry_m0.json'))['orbits']
regular={tuple(v[0]):v[1] for v in H};assert len(regular)==498 and sum(regular.values())==95040
assert not regular.keys()&J.keys()
for f,w in J.items():
    E=[(i,x) for i,x in enumerate(f) if x]
    assert len(E)==3 and xor(F[i] for i,x in E)==0
    assert all(x.bit_count()==3 and rank(bits(x))==2 and any(set(bits(x))<=g for g in G) for i,x in E)
    A=[dy(b,F[i]) for i,x in E for b in bits(x)]
    assert len(A)==9 and rank(A)==5 and all(rank(A[:i]+A[i+1:])==5 for i in range(9))
B={tuple(t[:7]):t[7:] for t in read('_rank2.txt')};assert {f:t[0] for f,t in B.items()}==J
for t in B.values():
    assert t[1:5]==[3,3,0,0]
    assert rank(bits(t[-2]))==3
L={tuple(t[:7]):t[7:] for t in read('_two_pair_line.txt')};assert {f:t[0] for f,t in L.items()}==J
assert all(t[-2]==0 and t[2]<65536 for t in L.values())
stats={}
for p in ('single_double','square'):
    Q={}
    for l in open(base+'_'+p+'.txt'):
        t=l.split();assert t[0]=='profile' and len(t)==18
        f=tuple(map(int,t[1:8]));w,r,n,graphs,incomplete,event,edges,a,b,c=map(int,t[8:])
        assert incomplete==a==b==c==0 and f not in Q
        Q[f]=w
    assert Q==J
    stats[p]=sum(int(l.split()[14]) for l in open(base+'_'+p+'.txt'))
out={'old_orbits':len(regular),'old_weight':sum(regular.values()),'skew_orbits':len(J),'skew_weight':sum(J.values()),'edges':stats,'k8_covered':True,'new_unresolved':0}
Path(base+'_verify.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
