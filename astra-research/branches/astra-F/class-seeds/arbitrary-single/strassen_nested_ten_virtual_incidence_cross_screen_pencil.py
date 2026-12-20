#!/usr/bin/env python3
from collections import defaultdict, Counter
from itertools import permutations,combinations
from functools import lru_cache
import json
from strassen_nested_quota3_nine_code_utility import xor,bits,rank
N='strassen_nested_quota5_ten_d5_s11'
F=set(map(tuple,json.load(open(N+'_frontier_m0.json'))['remaining']))
S={(q,c) for q,g,h,k,c,u in (map(int,l.split()) for l in open(N+'_pencil_embeddings_m0.txt')) if u}
assert S<=F and len(S)==36
Q5=[list(map(int,l.split()))[7:17] for l in open('strassen_nested_quota5_ten_complete_codes_m0.txt').read().splitlines()[1:]]
I={u:c for c,u in (map(int,l.split()) for l in open('strassen_nested_quota5_ten_complete_codes_alias_m0.txt'))}
P5=[tuple(xor(1<<p[j] for j in bits(u)) for u in range(32)) for p in permutations(range(5))]
def space(V):
 Z=[0]
 for x in V:
  if x not in Z:Z+=[p^x for p in Z]
 return Z
def id5(A):
 B=[0];X=[]
 for a in A:
  if a in B:continue
  B+=[a^b for b in B];X.append(a)
 assert len(B)==32
 R=list(A)
 for x in X:R.remove(x)
 T=[B.index(a) for a in R]
 v=min(sum(x<<(5*j) for j,x in enumerate(reversed(sorted(e[a] for a in T)))) for e in P5)
 return I[v]
GL3=[p for p in permutations(range(1,8),3) if rank(p)==3];assert len(GL3)==168
P3=[tuple(xor(p[j] for j in bits(x)) for x in range(8)) for p in GL3]
I3={}
for i,C in enumerate(json.load(open('strassen_nested_quota3_ten_full_codes_m0.json'))['orbits']):
 for p in P3:
  q=tuple(sorted(p[x] for x in C['quotient']));assert I3.get(q,i)==i;I3[q]=i
I4={};M4=[list(map(int,l.split()))[6:16] for l in open('strassen_nested_quota4_ten_complete_codes_m0.txt').read().splitlines()[1:]]
def encode4(A):return sum(n<<(2*(v-1)) for v,n in Counter(A).items())
rep4={encode4(A):i for i,A in enumerate(M4)}
gen4=((2,1,4,8),(1,4,2,8),(1,2,8,4),(3,2,4,8))
pm=[[2*(xor(t[j] for j in bits(v))-1) for v in range(1,16)] for t in gen4]
@lru_cache(None)
def id4(z):
 if z in I4:return I4[z]
 seen={z};Q=[z]
 for x in Q:
  for t in pm:
   u=x;v=0
   for j in range(15):
    if not u:break
    v|=(u&3)<<t[j];u>>=2
   if v not in seen:seen.add(v);Q.append(v)
 k=rep4[min(seen)];I4.update((v,k) for v in seen);return k
Sub={1:[(u,) for u in range(1,32)],2:[(u,v) for u,v in combinations(range(1,32),2) if u^v>v]}
assert len(Sub[2])==155
def quot(A,B):
 W=space(B);m=len(W);C=list(W)
 for i in range(5): 
  u=1<<i
  if u not in C:C+=[v^u for v in C]
 assert len(C)==32
 Q=tuple(sorted(C.index(x)//m for x in A))
 return Q if Q[0] and max(Counter(Q).values())<=3 else None
P={q:defaultdict(set) for q in (3,4)};E={}
for q,v in sorted(S):
 A=Q5[v]
 assert id5(A)==v
 E[q,v]={}
 for d in (1,2):
  ids=set();c0=0
  for B in Sub[d]:
   if (R:=quot(A,B)) is None:continue
   c0+=1;ids.add(I3[R] if d==2 else id4(encode4(R)))
  E[q,v][5-d]=(c0,sorted(ids))
  P[5-d][q]|=ids
print('virtual to actual q3 counts',[(q,len(P[3][q])) for q in range(6)],'q4',[(q,len(P[4][q])) for q in range(6)])
N3='strassen_nested_quota3_ten_d5'
Z=json.load(open(N3+'_rectangle_intersect_parity_m0.json'))
H3=[list(map(int,l.split()))[3:] for l in open('strassen_nested_quota3_ten_rank5_full_rectangle_parity_checked_m0.txt')]
codes3=[(I3.get(tuple(sorted(x&7 for x in A))),id5(A)) for A in H3]
T0=json.load(open(N3+'_rectangle_colored_pack_m0.survivors.json'));assert set(map(int,T0))=={0,2,3,4}
W={(int(q),j,codes3[h][0]) for q,L in T0.items() for j,h in L if codes3[h][0] is not None and (int(q),codes3[h][1]) in S}
L=[];C0=Counter();L0=Counter()
for q,i,j,w,V in Z['charts']:
 Y=[c for c in V if ((q,j,c) in W if str(q) in T0 else c in P[3][q])]
 C0[q]+=len(V);L0[q]+=len(Y)
 if Y:L.append((q,i,j,w,Y))
print('q3 augmented before',sum(C0.values()),'cross-filter',sum(L0.values()),'geometry results',sorted(L0.items()))
N4='strassen_nested_quota4_ten_r5_s11'
G=json.load(open(N4+'_embeddings_m0.map.json'))
L4=[(G[i][0],i,c) for i,w,c,m,u in (map(int,l.split()) for l in open(N4+'_embeddings_m0.txt')) if u]
A4=[t for t in L4 if t[2] in P[4][t[0]]]
print('q4 deficient before',len(L4),'cross-filter',len(A4),'geometry results',sorted(Counter(q for q,i,c in A4).items()))
json.dump({'virtual_geometry_codes':sorted(S),'projection_cases':[(q,v,D) for (q,v),D in E.items()],'q3_before':sum(C0.values()),'q3_after':sum(L0.values()),'q3_charts':L,'q4_before':len(L4),'q4_after':len(A4),'q4_cells':A4},open('strassen_nested_ten_virtual_incidence_cross_screen_pencil_m0.json','w'),separators=(',',':'))
