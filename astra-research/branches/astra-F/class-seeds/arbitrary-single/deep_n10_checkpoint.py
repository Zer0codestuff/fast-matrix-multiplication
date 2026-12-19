#!/usr/bin/env python3
"""Certify intersections of uniquely minimal n10 types and exterior obstructions."""
from local_outer_mod4_obstruction import *
D=json.loads((H/'deep_removals_types_AT47_n10_orbits.json').read_text())
P0=H/'deep_removals_AT47_n10_postcodim1_masks_local_outer_mod4_0_201_isotopes.journal.jsonl'
P1=H/'deep_n10_fast_min.journal.jsonl';ct=Counter()
owner={m:i for i,d in enumerate(D) for m in d['masks']}
assert len(owner)==284268
W,_=orbits(owner,'AT47')
cached={}
for l in P0.read_text().splitlines():
    try:j,r=json.loads(l)
    except json.JSONDecodeError:continue
    cached[j]=r
unique=set();other={}
for l in P1.read_text().splitlines():
    try:X=json.loads(l)
    except json.JSONDecodeError:continue
    V=X['decompositions']
    if len(V)==1 and len(V[0])==10:unique.add(X['type'])
    else:other[X['type']]=list(map(len,V))
D0=H/'deep_n10_AT47_cross_exact.json';portable=set()
if D0.exists():
    X=json.loads(D0.read_text())
    unique.update(map(int,X['known_unique']))
    portable.update(map(int,X['no_binary_disjoint']))
ct['known_unique_types']=len(unique);ct['known_unique_masks']=sum(len(D[i]['masks']) for i in unique)
blocks=[];rest=[]
for j,orbit in W:
    if j not in cached:continue
    I={owner[k] for k in orbit};assert len(I)==1
    i=next(iter(I))
    ct['tested_masks']+=len(orbit);ct['tested_orbits']+=1
    if not cached[j]:
        ct['outer_blocked_conditional']+=len(orbit)
        if i in unique:ct['proven_blocked']+=len(orbit);blocks.extend(orbit)
    elif i in unique:rest.extend(orbit)
B=set(blocks);Q=set(rest);T=H/'deep_n10_AT47_fano.jsonl';own={}
if T.exists():
    for l in T.read_text().splitlines():
        try:x=json.loads(l)
        except json.JSONDecodeError:continue
        if x['status']!='complete':continue
        i=x['type'];assert i in unique
        if not x['local']:own[i]=set(D[i]['masks'])
        else:
            c=defaultdict(list)
            for y in x['ambient']:c[tuple(y['orbit'])].append(y['compatible_mod4'])
            own[i]={m for orb,L in c.items() if len(L)==len(x['local']) and not any(L) for m in orb}
transported={m for i in portable for m in D[i]['masks']}
direct_exact=set()
for f in H.glob('rank47_local_exact_AT47_n10_*.json'):
    x=json.loads(f.read_text());i=x['type']
    if x['result'] is False:
        assert i in unique
        direct_exact.update(D[i]['masks'])
ct['local_binary_transferred']=len(transported-B);B.update(transported)
for i,S in own.items():
    ct['additionally_closed_own_Fano']+=len(S-B);B.update(S)
ct['additionally_closed_own_CP']=len(direct_exact-B);B.update(direct_exact)
Q-=B
ct['all_proved_closed']=len(B);ct['remaining_deep']=len(owner)-len(B)
P=H/'deep_n10_latest_checkpoint.json'
P.write_text(json.dumps({'counts':ct,'types_with_other_minimal':other,'proven_blocked':sorted(B),'known_unique_not_blocked':sorted(Q)},separators=(',',':'))+chr(10))
print(dict(ct),'other minimal types',other,flush=True)
