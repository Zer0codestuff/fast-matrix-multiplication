#!/usr/bin/env python3
"""Expand a necessary triangle-map orbit to a superset of full GL5 embeddings."""
from itertools import permutations,product
import json,sys
from pathlib import Path
from strassen_nested_quota4_nine_code_sat import echelon,reduce,bits,xor
D=json.load(open('strassen_nested_quota4_nine_full_codes.json'))['orbits'];T=D[16]['weight3'];B=D[16]['formal_image_basis'];assert len(echelon(T))==5 and len(B)==5
F=echelon(T);M=[]
for m in B:
 r,k=reduce(F,m);assert not r;M.append(k)
S={};K=[]
for k in range(9):S.setdefault(sum(t>>k&1 for t in T),[]).append(k)
S=list(S.values());P=set();Ptrue=set();C=D[16]['quotient'];Rel=[v for v in range(512) if not xor(C[j] for j in bits(v))];assert len(Rel)==32
for q in product(*(permutations(v) for v in S)):
 h={u:v for s,t in zip(S,q,strict=True) for u,v in zip(s,t,strict=True)}
 V=[sum(1<<h[i] for i in bits(m)) for m in T]
 if set(V)==set(T):
  a=tuple(T.index(m) for m in V);P.add(a)
  if all(not xor(C[h[j]] for j in bits(v)) for v in Rel):Ptrue.add(a)
assert P and Ptrue
canonical='--canonical' in sys.argv
unpack=lambda m:tuple((m>>(5*i))&31 for i in range(len(T)))
pack=lambda V:sum(x<<(5*j) for j,x in enumerate(V))
A={};files=[p for p in sys.argv[1:] if p!='--canonical'] or ['strassen_nested_quota4_nine_triangle_network_join_m0.txt']
for f in files:
 d={}
 for i,a,b,c,k,*L in (list(map(int,l.split())) for l in open(f)):
  if k==16:d[i,a,b,c]=set(L)
 if not A:A=d
 else:
  assert all(k in A for k in d)
  for k,L in d.items():A[k]&=L
print('triangle symmetries',len(P),'true code symmetries',len(Ptrue),'gauges',sum(bool(q) for q in A.values()),'mapped charts',sum(map(len,A.values())),file=sys.stderr)
B0={};A0=[]
for (i,a,b,c),L in A.items():
 Z=set()
 for m in L:
  if m not in B0:
   u=unpack(m);W=set()
   for p in P:
    r=[u[j] for j in p]
    if canonical and pack(r)!=min(pack(r[j] for j in q) for q in Ptrue):continue
    V=[xor(r[j] for j in bits(x)) for x in M];assert len(echelon(V))==5
    assert all(r[j]==xor(V[k] for k in bits(reduce(echelon(B),t)[1])) for j,t in enumerate(T))
    W.add(pack(V))
   B0[m]=W
  Z.update(B0[m])
 if Z:A0.append((i,a,b,c,sorted(Z)))
Path('strassen_nested_quota4_nine_code16_network_gauge_maps'+('_canonical' if canonical else '')+'_m0.json').write_text(json.dumps(A0,separators=(',',':'))+'\n')
print('full-map candidates',sum(len(x[-1]) for x in A0),'exact tuple rows',len(A0),file=sys.stderr)
