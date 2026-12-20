#!/usr/bin/env python3
"""All ten-slot selections of omitted native output factors spanning dimension six, modulo verified symmetries."""
from pathlib import Path
from itertools import product, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import sys,json
P=Path('.')
m=int(sys.argv[1]) if len(sys.argv)>1 else 0
d=int(sys.argv[2]) if len(sys.argv)>2 else 6
D=[list(map(int,l.split())) for l in (P/f'strassen_nested_quota3_minimal_rank2_rectangle_m{m}.in').read_text().splitlines()]
F=D[:7];G=[list(zip(row[::3],row[1::3],row[2::3])) for row in D[8:]]
L=[list(map(int,l.split())) for l in (P/f'strassen_nested_quota2_gauge_line_join_m{m}.in').read_text().splitlines()[-6:]]
Fx=[t[2] for t in F]
def xor(T):
 z=0
 for a in T:z^=a
 return z
def bits(m):
 while m:
  b=m&-m;m^=b;yield b.bit_length()-1
def fx(M,x):return xor(M[j] for j in bits(x))
def plane(A):
 B={0}
 for a in A:B|={b^a for b in B}
 return sum(1<<b for b in B)
def size(x):return x.bit_count()
def rk(P):return size(P).bit_length()-1
def places(X):return sum(1<<x for x in X)
def kn(x,y):return xor(y<<(4*i) for i in bits(x))
def linear(p,q):
 B=[None]*4
 for x,y in zip(p,q,strict=True):
  while x:
   k=x.bit_length()-1
   if B[k] is None:B[k]=(x,y);break
   v,w=B[k];x^=v;y^=w
  if not x and y:return None
 if any(x is None for x in B) or rk(plane(y for x,y in B))!=4:return None
 D=[]
 for j in range(4):
  x=1<<j;y=0
  while x:
   v,w=B[x.bit_length()-1];x^=v;y^=w
  D.append(y)
 assert all(fx(D,x)==y for x,y in zip(p,q))
 return D
Ix={frozenset((a,b) for a,b,c in g):i for i,g in enumerate(G)}
assert len(Ix)==36
inmaps=[]
for R in L:
 A,B=R[:4],R[4:];Cc={0:0};perm=[]
 for g in G:
  V=[(fx(A,a),fx(B,b),c) for a,b,c in g]
  j=Ix[frozenset((a,b) for a,b,c in V)];perm.append(j)
  q={(a,b):c for a,b,c in G[j]}
  for a,b,c in V:
   t=q[a,b];assert c not in Cc or Cc[c]==t;Cc[c]=t
 assert set(Cc)==set(Cc.values())==set(range(16)) and len(set(perm))==36
 assert all(Cc[a^b]==Cc[a]^Cc[b] for a,b in product(range(16),repeat=2))
 inmaps.append([Cc[x] for x in range(16)])
outer=[]
for p in permutations(range(7)):
 maps=[linear([f[j] for f in F],[F[i][j] for i in p]) for j in range(3)]
 if all(maps):outer.append(p)
assert len(outer)==6,outer
byD=defaultdict(set);Gm=defaultdict(int)
for j,g in enumerate(G):
 C=[t[2] for t in g]
 assert len(set(C))==7
 for v in range(128):
  x=places(C[i] for i in bits(v));h=plane(bits(x));byD[rk(h)].add(x);Gm[x]|=1<<j
byD={d:sorted((s,plane(bits(s)),size(s)) for s in x) for d,x in byD.items()}
oc=[rk(plane(Fx[i] for i in bits(v))) for v in range(128)]
cap=[0,1,3,5,7]
imaps=[{x:places(M[j] for j in bits(x)) for x in Gm} for M in inmaps]
locmin={}
for x in Gm:
 if x in locmin:continue
 Q=[x];V={x}
 for p in Q:
  for M in imaps:
   z=M[p]
   if z not in V:V.add(z);Q.append(z)
 h=min(V)
 locmin.update((z,h) for z in V)
S=set();shapes=Counter();qs=[]
for e in product(range(5),repeat=7):
 n=sum(cap[x] for x in e)
 if n<10 or any(tuple(e[j] for j in p)<e for p in outer):continue
 if sum(oc[sum(1<<i for i,x in enumerate(e) if x>=t)] for t in range(1,5))!=d:continue
 uk=next(i for i in range(128) if oc[i]==size(i) and all(e[j] for j in bits(i)) and sum(e[j] for j in bits(i))==d)
 K=list(bits(uk));N=[i for i in range(7) if e[i] and not (uk>>i&1)]
 coeffs={xor(Fx[K[j]] for j in bits(q)):list(bits(q)) for q in range(1<<len(K))}
 ndis=n-10;key=tuple(sorted((x for x in e if x),reverse=True));before=len(S)
 @lru_cache(None)
 def options(d,allowed):
  return [(x,n) for x,h,n in byD[d] if not h&~allowed and n>=cap[d]-ndis]
 for I in product(*(tuple((x,h,n) for x,h,n in byD[e[i]] if n>=cap[e[i]]-ndis and (i!=K[0] or locmin[x]==x)) for i in K)):
  dep=[]
  for j in N:
   a=65535
   for l in coeffs[Fx[j]]:a&=I[l][1]
   dep.append(options(e[j],a))
  sub=10-sum(n for x,h,n in I)
  for R in product(*dep):
   if sum(n for x,n in R)!=sub:continue
   patch=[0]*7
   for i,(x,h,n) in zip(K,I):patch[i]=x
   for i,(x,n) in zip(N,R):patch[i]=x
   S.add(tuple(patch))
 shapes[key]+=len(S)-before
 qs.append((e,len(S)-before))
assert sum(shapes.values())==len(S)
print('normalized representatives before orbit stitching',len(S),dict(shapes),flush=True)
rem=set(S);orbits=[];dis=Counter()
imaps=[{x:places(M[j] for j in bits(x)) for x in Gm} for M in inmaps]
for u in sorted(S):
 if u not in rem:continue
 Q=[u];seen={u}
 for v in Q:
  for M in imaps:
   w=tuple(M[x] for x in v)
   if w not in seen:seen.add(w);Q.append(w)
  for p in outer[1:]:
   w=tuple(v[j] for j in p)
   if w not in seen:seen.add(w);Q.append(w)
 assert (216*6)%len(seen)==0
 rem.difference_update(seen);orbits.append((min(seen),len(seen)));dis[len(seen)]+=1
orbits.sort()
print('orbits',len(orbits),dict(dis))
Ssum=sum(n for f,n in orbits)
shapes=Counter()
Rect=[]
for i in range(7):
 for j in range(i+1,7):
  for k in range(j+1,7):
   if Fx[i]^Fx[j]^Fx[k]:continue
   for x in range(1,16):
    for y in range(x+1,16):
     if x^y>y:Rect.append(((i,j,k),places((x,y,x^y))))
classes=Counter();reps=[]
for f,n in orbits:
 best=max(sum(size(f[k]&mask) for k in I) for I,mask in Rect)
 p=tuple(sorted((rk(plane(bits(s))) for s in f if s),reverse=True))
 shapes[p]+=n
 classes[p,best]+=n
 reps.append((f,n,best,p))
print('rectangle intersections',dict(classes))
J={'mode':m,'unique':Ssum,'shapes':[(k,n) for k,n in sorted(shapes.items())],'outer':outer,'orbits':reps,'rectangle_intersections':[(p,n) for p,n in sorted(classes.items())]}
(P/f'strassen_nested_quota3_nine_d{d}_reduced_geometry_m{m}.json').write_text(json.dumps(J,separators=(',',':'))+'\n')
(P/f'strassen_nested_quota3_nine_d{d}_reduced_geometry_m{m}.in').write_text('\n'.join(' '.join(map(str,(*x,n))) for x,n in orbits)+'\n')
