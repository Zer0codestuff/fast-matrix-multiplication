"""Projected circuits and exact small unpeelable helper sets against the rank-14 packet."""
import argparse,collections,itertools,json,time
p=argparse.ArgumentParser();p.add_argument('--width',type=int,default=5);p.add_argument('--max-states',type=int,default=3000000);p.add_argument('--seconds',type=int,default=50);a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A787-unrestricted-active-14-rank.json'))['component']
def bt(V):return sum(1<<j for j,x in enumerate(V)if x%2)
def R(x,B):
 for k,v in sorted(B.items(),reverse=True):
  if x>>k&1:x^=v
 return x
def basis(V):
 B={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i in B:v^=B[i]
   else:B[i]=v;break
 return B
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
T=[list(map(bt,O[k]))for k in 'uvw'];B=[basis(T[k][j]for j in I)for k in range(3)]
A=[[R(x,b)for x in row]for row,b in zip(T,B)]
H=[j for j in range(313)if j not in I]
assert 1<=a.width<=5
Z=[]
for ax in range(3):
 G=collections.defaultdict(list)
 for j in H:G[A[ax][j]].append(j)
 C=collections.defaultdict(set)
 C[1].update(1<<i for i in G.pop(0,[]))
 for Q in G.values():
  C[2].update((1<<i)|(1<<j)for i,j in itertools.combinations(Q,2))
 K=sorted(G);P=collections.defaultdict(list)
 for v,w in itertools.combinations(K,2):P[v^w].append((v,w))
 def add(L):
  for P0 in itertools.product(*(G[x]for x in L)):
   C[len(L)].add(sum(1<<j for j in P0))
 if a.width>=3:
  for z in K:
   for x,y in P.get(z,[]):
    if y<z:add((x,y,z))
 if a.width>=4:
  for J in P.values():
   for (u,v),(x,y) in itertools.combinations(J,2):
    if u<x and v<x:add((u,v,x,y))
 if a.width>=5:
  for u,v,w in itertools.combinations(K,3):
   for r,s in P.get(u^v^w,[]):
    if w<r:add((u,v,w,r,s))
 # Minimality automatic for <=5 distinct nonzero grades: a proper circuit would leave
 # an XOR-zero complement of size 1 or 2, impossible.
 Z.append(C)
 print('axis',ax,'circuits',[(k,len(v))for k,v in sorted(C.items())if k<=a.width],flush=True)
Y=[[[]for _ in range(313)]for _ in range(3)]
for ax,C in enumerate(Z):
 for k,F in C.items():
  if k>a.width:continue
  for c in sorted(F):
   for j in bits(c):Y[ax][j].append(c)
t0=time.monotonic();states=set();final=set();scanned=0;complete=True
def rec(A0,A1,A2):
 global scanned,complete
 N=(A0,A1,A2)
 if N in states:return
 states.add(N);scanned+=1
 if scanned>=a.max_states or time.monotonic()-t0>=a.seconds:complete=False;return
 S=A0|A1|A2;P=(A0&A1)|(A0&A2)|(A1&A2)
 if P==S:final.add(S);return
 v=(S^P)&-(S^P);j=v.bit_length()-1
 for k in range(3):
  if N[k]&v:continue
  for C in Y[k][j]:
   if (S|C).bit_count()>a.width:continue
   R=list(N);R[k]|=C
   rec(*R)
   if not complete:return
for k,C in enumerate(Z):
 if not complete:break
 for d in sorted(C):
  if d>a.width:continue
  for c in sorted(C[d]):
   N=[0]*3;N[k]=c;rec(*N)
   if not complete:break
  if not complete:break
# If a nonminimal unpeelable set contains a detected closure, grow/recheck all supersets.
# The recursion stopped when first closed. Larger unpeelable sets may require an intervening
# enlargement that itself is peelable, so enumerate from minima rather than only one-step closure.
mins=[]
for S in sorted(final,key=lambda c:(c.bit_count(),c)):
 if not any(w&S==w for w in mins):mins.append(S)
print('states',scanned,'complete',complete,'closures',len(final),'minimal',collections.Counter(z.bit_count()for z in mins),
 'examples',[list(bits(z))for z in mins[:25]],flush=True)
with open(f'FMM-A790-helper-overlap-circuit-cover-w{a.width}.json','x')as f:
 json.dump(dict(component=I,width=a.width,complete=complete,states=scanned,closure_count=len(final),
   circuits=[[k,[(size,len(v))for size,v in sorted(C.items())if size<=a.width]]for k,C in enumerate(Z)],
   minimum_closures=[list(bits(z))for z in mins]),f,indent=2);f.write('\n')
