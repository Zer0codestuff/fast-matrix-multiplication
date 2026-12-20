#!/usr/bin/env python3
"""Check all last code16 charts and the anchor coverage; does not assume q3,k8 is closed."""
from pathlib import Path
import json,re
S='strassen_nested_quota4_nine_'
def rows(p):
    return [list(map(int,l.split())) for l in open(p)]
J=json.load(open(S+'tiled_live_preF167.json' if Path(S+'tiled_live_preF167.json').exists() else S+'tiled_live_m0.json'))
assert J['cells']==[[2,16,216]]
src=rows(S+'triangle_network_fourleaf_c16_m0.txt')
new={}
for i,a,b,c,k,*Q in src:
    if not Q: continue
    assert (i,k)==(2,16)
    assert (i,a,b,c) not in new
    new[(i,a,b,c)]=Q
I=rows(S+'code16_literal_network_m0.in')
inp={}
for l in I:
    i=l[0]; a,b,c,n=l[11:15]; Q=l[15:]
    assert n==len(Q)==len(set(Q));inp[(i,a,b,c)]=Q
assert inp==new and len(new)==438 and sum(map(len,new.values()))==876
out=rows(S+'code16_literal_network_index_m0.txt')
assert all(len(l)==4 for l in out) and [tuple(l) for l in out]==list(inp)
scan=rows(S+'code16_literal_network_m0.txt')
assert out[:len(scan)]==scan
A=rows('strassen_nested_quota4_rank3_literal_atlas_m0.in')
B=rows('strassen_nested_quota4_rank3_literal_atlas_c16_m0.in')
for l,r in zip(A,B,strict=True):
    assert l[0]==r[0] and len(l)==l[1]+2 and len(r)==r[1]+2
    assert set(r[2:])<=set(l[2:])
assert [p[1] for p in B]==[0,0,0,0,102,0,102]
log=Path(S+"code16_literal_network_index_m0.log").read_text()

assert log.startswith('tuples 438 excluded 438 charts 876 chart negatives 876 ') and log.rstrip().endswith(' incomplete 0')
print('438 exact output keys, 876 input charts, all negative; independent scan prefix',len(scan),'; all 204 anchor blocks covered')
