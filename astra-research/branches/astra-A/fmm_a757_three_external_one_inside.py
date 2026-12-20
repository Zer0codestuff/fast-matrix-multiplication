"""Generate external rank-one coset triples from all rank-two chords of the complete raw dictionary."""
import json,itertools,collections,argparse,time
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--seconds',type=int,default=80);p.add_argument('--triple-cap',type=int,default=400000);p.add_argument('--paid',type=int,default=4);a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));s,t=[i for i in range(3)if i!=a.axis]
P0=json.load(open(f'FMM-A735-full-physical-raw-rankone-axis{a.axis}-min1-seed2.json'));assert P0['status']=='unsatisfiable'
D=[49,63,63];e=D[t]
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
def pair(u,v):return sum(v<<(i*e)for i in bits(u))
def xsum(G):
 x=0
 for u in G:x^=u
 return x
T0=list(zip(*(list(map(bt,O[p]))for p in 'uvw')));R=[pair(v[s],v[t])for v in T0]
Q={}
for i,x in enumerate(R):
 c=1<<i
 while x:
  k=x.bit_length()-1
  if k not in Q:Q[k]=(x,c);break
  y,b=Q[k];x^=y;c^=b
 assert x
M=mask(Q)
def red(x):
 c=0;n=x&M
 while n:
  j=n.bit_length()-1;y,b=Q[j];x^=y;c^=b;n=x&M
 return x,c
A=[]
for V in P0['verified_solutions']:
 u,v=mask(V['first']),mask(V['second']);h=mask(V['anchors'])
 assert red(pair(u,v))==(0,h)
 A.append((u,v,h))
G=collections.defaultdict(dict);ch=0;t0=time.monotonic();done=True
for i,(u,v,x) in enumerate(A):
 if time.monotonic()-t0>a.seconds/2:done=False;break
 for w,z,y in A[i+1:]:
  if u==w or v==z:continue
  ch+=1;c=x^y
  for p0,q0 in [((u,v^z),(u^w,z)),((u^w,v),(w,v^z))]:
   q,b=red(pair(*p0))
   if not q:continue
   v0=G[q]
   if p0 in v0:assert v0[p0]==b
   v0[p0]=b
   if q0 in v0:assert v0[q0]==b^c
   v0[q0]=b^c
S=collections.Counter(map(len,G.values()));print(a.axis,'raw ranktwo chords',ch,'cosets',len(G),'sizes',dict(S),'first complete',done,flush=True)
def solve_maps(code_buckets,k,threshold):
 # Pick a basis of actually matched code rows, preserving all possible lower-dimensional assignments.
 A=sorted(code_buckets)
 for n0 in range(1,min(k,len(A))+1):
  for B in itertools.combinations(A,n0):
   C={}
   for j,x in enumerate(B):
    y=1<<j
    while x:
     r=x.bit_length()-1
     if r not in C:C[r]=(x,y);break
     w,z=C[r];x^=w;y^=z
    if not x:break
   if len(C)!=n0:continue
   def red(x):
    y=0
    for j,(u,v)in sorted(C.items(),reverse=True):
     if x>>j&1:x^=u;y^=v
    return x,y
   G=[(x,red(x)[1])for x in A if red(x)[0]==0]
   if sum(max(map(len,code_buckets[x].values()))for x,_ in G)<threshold:continue
   for Z in itertools.product(*(code_buckets[x]for x in B)):
    H=[h for x,q in G for h in code_buckets[x].get(xsum(Z[j]for j in bits(q)),[])]
    if len(H)<threshold:continue
    M={}
    for i,(u,v)in sorted(C.items()):
     assert u>>i&1
     M[i]=xsum(Z[j]for j in bits(v))^xsum(M.get(j,0)for j in bits(u^(1<<i)))
    yield H,[M.get(i,0)for i in range(k)]
def matches(C):
 k=len(C);G=collections.defaultdict(lambda:collections.defaultdict(list))
 for i in bits(xsum(C)):
  pass
 A0=0
 for u in C:A0|=u
 if A0.bit_count()<k+2:return
 for i in bits(A0):
  c=mask(j for j,v in enumerate(C)if v>>i&1)
  G[c][T0[i][a.axis]].append(i)
 if sum(max(map(len,V.values()))for V in G.values())<k+2:return
 yield from solve_maps(G,k,k+2)
def keep(H,V,A0,inside):
 U0=set(H);base=A0[-1][1]
 C=[x^base for _,x in A0[:-1]]+[inside[2]];zv=[V[0],V[1],V[0]^V[1],V[2]]
 W=[]
 for i,p in enumerate(T0):
  if i in U0:continue
  p=list(p);p[a.axis]^=xsum(V[j]for j,x in enumerate(C)if x>>i&1)
  if all(p):W.append(p)
 for i,(p,c) in enumerate(A0+(((inside[0],inside[1]),inside[2]),)):
  if not zv[i]:continue
  u,v=p;z=[0]*3;z[s]=u;z[t]=v;z[a.axis]=zv[i]
  W.append(z)
 truth={(7*i+k,9*k+j,7*j+i)for i,k,j in itertools.product(range(7),range(7),range(9))}
 S=set()
 for p in W:S.symmetric_difference_update(itertools.product(*[list(bits(i))for i in p]))
 assert S==truth and len(W)<=312
 V=dict(n=O['n'],m=len(W))
 for i,k in enumerate('uvw'):V[k]=[[int(v[i]>>j&1)for j in range(D[i])]for v in W]
 with open(f'FMM-A757-three-external-one-inside-free{a.axis}-F2-exact{len(W)}.json','x')as file:json.dump(V,file,separators=(',',':'));file.write('\n')
 return len(W)
count=0;sup=0;found=[];hist=collections.Counter();stop=False
index=collections.defaultdict(set)
for i,(u,v,x) in enumerate(A):
 for j in bits(x):index[j].add(i)
for q,atoms in sorted(G.items(),key=lambda z:-len(z[1])):
 if len(atoms)<3:break
 for P in itertools.combinations(atoms.items(),3):
  if count>=a.triple_cap or time.monotonic()-t0>a.seconds:stop=True;break
  sup+=1
  C=[c^P[-1][1] for atom,c in P[:-1]]
  F=set().union(*(index[i]for i in bits(C[0]|C[1])))
  for i0 in F:
   u,v,x=A[i0]
   count+=1
   for H,V in matches(C+[x]):
    R0=keep(H,V,P,A[i0]);found.append(dict(removed=H,rank=R0,coset=hex(q),external_dyads=[[str(x),str(y)]for (x,y),_ in P],inside_support=list(bits(x))))
    print('FOUND',a.axis,H,R0,flush=True);stop=True;break
   if found:break
  if stop:break
 if stop:break
print('triples',sup,'connected combos',count,'possible witness',len(found),'stopped',stop,flush=True)
with open(f'FMM-A757-three-external-one-inside-free{a.axis}.json','x')as file:json.dump(dict(axis=a.axis,ranktwo_chords=ch,cosets=len(G),coset_histogram=S,triple_tests=sup,connected_combos=count,stopped=stop,complete_chords=done,findings=found),file,indent=2);file.write('\n')
