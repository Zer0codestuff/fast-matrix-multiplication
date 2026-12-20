#!/usr/bin/env python3
import json,collections
from pathlib import Path
P='strassen_nested_quota3_ten_d5_rectangle_colored_pack_m0';A=json.load(open(P+'.map.json'));O={i:set(v) for i,*v in (list(map(int,l.split())) for l in open(P+'.txt'))};Y={j:set(c) for j,p,c in A['profiles']};assert set(O)=={r[0] for r in A['masks']} and all(V<=Y.keys() for V in O.values());D=collections.defaultdict(set);N=collections.defaultdict(set);C=collections.defaultdict(set);Z=collections.Counter();R=collections.Counter();J=set()
for j,e,m,L in A['masks']:
 c=set().union(*(Y[v] for v in O[j]));assert c<={r[0] for r in A['codes']};J|=c
 for i,k,w in L:
  D[i].update((k,r) for r in c);N[i].add(k);C[i].add(j);Z[i]+=w
  if c:R[i]+=w
G=json.load(open('strassen_nested_quota3_ten_d5_geometry_m0.json'));S={}
for i in sorted(N):
 cc=sorted({r for k,r in D[i]});T=len({k for k,r in D[i]});S[i]=(len(N[i]),T,len(cc),len(D[i]),Z[i],R[i]);print(i,'initial extensions, surviving extensions, parity orbits, extension-orbit rows, gauge extensions tested/surviving',S[i]);
print('total distinct parity orbits',len(J),'surviving extension rows',sum(v[1] for v in S.values()),'extension-orbit pairs',sum(v[3] for v in S.values()),'weighted extension exclusions',sum((v[0]-v[1])*G[i][1] for i,v in S.items()))
assert set(S)=={0,2,3,4} and sum(v[3] for v in S.values())==13548
Path(P+'.survivors.json').write_text(json.dumps({i:sorted(V) for i,V in D.items()},separators=(',',':'))+'\n')
