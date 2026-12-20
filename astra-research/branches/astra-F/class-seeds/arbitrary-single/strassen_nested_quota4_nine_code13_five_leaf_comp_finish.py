#!/usr/bin/env python3
import json,math
from functools import lru_cache
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
F='strassen_nested_quota4_nine_code13_five_leaf_comp_m0';I=[];D={};Q={}
for l in open(F+'.in'):
 v=list(map(int,l.split()));k=(v[0],v[1],tuple(v[-4:-1]));assert k not in Q;Q[k]=v[-1];I.append(k)
for path in (F+'.txt',F+'.resume.txt'):
 for l in open(path):
  i,j,a,b,c,p,q=map(int,l.split());k=(i,j,(a,b,c));assert k not in D and Q[k]==p and not q&~p
  D[k]=q
assert list(D)==I and len(D)==60024
T={(i,tuple(g)):set(R) for i,g,R in json.load(open(F+'.chart_values.json'))}
@lru_cache(None)
def kept(i,g,M):
 n=M.bit_count()
 if n<7:return 0
 C=T[i,g]
 if math.comb(n,7)>=len(C):return sum(r&~M==0 for r in C)
 V=[1<<k for k in range(32) if M>>k&1]
 return sum(sum(x) in C for x in combinations(V,7))
R=defaultdict(Counter);left=[]
for i,j,ref,G in json.load(open(F+'.map.json')):
 v=0
 for g in G:
  g=tuple(g);v+=kept(i,g,D[i,ref,g])
 R[i]['checked']+=1;R[i]['surviving']+=bool(v);R[i]['gauge-chart maps']+=v
 if v:left.append((i,j,ref,v))
A=json.load(open('strassen_nested_quota4_nine_five_leaf_anchor_orbits_m0.json'))
closed={i for i,j,r,p,g in A['coverage']}- {i for i,j,r,p,g in A['coverage'] if (r,p) in {(i,j) for i,j,r,v in left}}
print({i:dict(v) for i,v in R.items()});print('fully excluded geometries',sorted(closed),'remaining representative anchors',len(left), 'of',sum(r['checked'] for r in R.values()))
Path(F+'.survivors.json').write_text(json.dumps({'counts':R,'left':left,'closed':sorted(closed)},separators=(',',':'))+'\n')
