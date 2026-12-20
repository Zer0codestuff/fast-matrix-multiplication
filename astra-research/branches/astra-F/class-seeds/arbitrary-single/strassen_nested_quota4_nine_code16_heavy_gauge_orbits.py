#!/usr/bin/env python3
"""Exact physical transports between surviving heavy gauge triples."""
from collections import Counter
from pathlib import Path
import json,sys
from strassen_nested_quota3_anchor_orbits import lin,act,bits,xor
D=[list(map(int,l.split())) for l in open('strassen_nested_quota3_minimal_rank2_rectangle_m0.in')]
F=list(map(tuple,D[:7]));G=[frozenset(zip(l[::3],l[1::3],l[2::3])) for l in D[8:]];I={g:i for i,g in enumerate(G)}
H={i:tuple(f) for i,(f,w,d,s) in enumerate(json.load(open('strassen_nested_quota3_nine_d5_geometry_m0.json'))['orbits'])}
L={(i,c) for i,c,w in json.load(open('strassen_nested_quota4_nine_tiled_live_m0.json'))['cells']}
code=int(sys.argv[1]) if len(sys.argv)>1 else 16
path='strassen_nested_quota4_nine_code16_network_gauge_maps_canonical_m0.json' if code==16 else 'strassen_nested_quota4_nine_code17_network_gauge_maps_tworank2free_even_canonical_m0.json'
raw=json.load(open(path));Q={(i,a,b,c) for i,a,b,c,V in raw if V and (i,code) in L}
G0=json.load(open('strassen_nested_quota4_nine_cap_anchor_orbits_m0.json'))['generators'];A=[]
for t,p,Ai,Bi,II,JJ,C in G0:
 # The stored generators were already proved to be exact physical outer,
 # inner or paired-mode actions. Recompute the complete inner-gauge map.
 assert sorted(p)==list(range(7))
 if t:
  V=tuple(I[frozenset((act(b,II),act(a,JJ),act(c,C)) for a,b,c in g)] for g in G)
 else:
  V=tuple(I[frozenset((act(a,II),act(b,JJ),act(c,C)) for a,b,c in g)] for g in G)
 assert len(set(V))==36
 A.append((p,C,V))

def move(state,g):
 f,gg=state;p,C,V=g;F=[0]*7;G=[-1]*7
 for e,x in enumerate(f):F[p[e]]=sum(1<<act(a,C) for a in bits(x))
 for e,u in enumerate(gg):
  if u>=0:G[p[e]]=V[u]
 return tuple(F),tuple(G)

def state(i,a,b,c):
 f=H[i];g=[-1]*7;E=[e for e,u in enumerate(f) if u.bit_count()>=2];assert len(E)==3
 for e,h in zip(E,(a,b,c),strict=True):g[e]=h
 return f,tuple(g)
A0={state(*t):t for t in Q};assert len(A0)==len(Q)
U=set(A0);Z=[]
while U:
 x=min(U,key=A0.__getitem__);V=[x];path={x:()}
 for v in V:
  for i,g in enumerate(A):
   y=move(v,g)
   if y not in path:V.append(y);path[y]=path[v]+(i,)
 T=U&path.keys(); assert x in T
 Z.append((A0[x],[(A0[t],path[t]) for t in sorted(T,key=A0.__getitem__)]));U-=T
assert len(Q)==sum(len(T) for x,T in Z)
print('code',code,'heavy gauge rows',len(Q),'orbit reps',len(Z),'per geometry',dict(sorted(Counter(v[0] for v,T in Z).items())))
p=f'strassen_nested_quota4_nine_code{code}_heavy_gauge_orbits_m0';Path(p+'.json').write_text(json.dumps(Z,separators=(',',':'))+'\n');Path(p+'.in').write_text(''.join(' '.join(map(str,v))+'\n' for v,T in Z))
