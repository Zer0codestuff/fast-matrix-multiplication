"""Find new exterior directions whose exact chord fibres join the difficult components of the saturated span."""
import argparse,collections,itertools,json,time
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--seconds',type=int,default=80);p.add_argument('--take',type=int,default=24)
a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));s,t=[i for i in range(3)if i!=a.axis]
F=json.load(open(f'FMM-A765-full-critical-grade-span-axis{a.axis}-seed2.json'));assert F['status']=='unsatisfiable'
D=[49,63,63];n=313;e=D[t]
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
def pair(u,v):return sum(v<<(i*e)for i in bits(u))
def xsum(G):
 x=0
 for u in G:x^=u
 return x
def rank(V):
 B={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=v;break
   v^=B[i]
 return len(B)
T0=list(zip(*(list(map(bt,O[p]))for p in 'uvw')));R=[pair(v[s],v[t])for v in T0]+[int(x,16)for x in F['grade_basis']]
A=[tuple(map(int,t))for t in F['known_atoms']+F['new_atoms']];assert all(pair(u,v)==xsum(R[i]for i in bits(x))for u,v,x in A)
P=list(range(len(R)))
def root(i):
 while P[i]!=i:i=P[i]
 return i
for u,v,x in A:
 H=list(bits(x));r=root(H[0])
 for j in H[1:]:P[root(j)]=r
G=collections.defaultdict(list)
for i in range(len(R)):G[root(i)].append(i)
E=sorted(G);idx={j:i for i,j in enumerate(E)}
roots=[idx[root(i)]for i in range(len(R))]
F0={i:T0[i][a.axis]for i in range(n)}
QQ={}
for i,x in enumerate(R):
 c=1<<i
 while x:
  k=x.bit_length()-1
  if k not in QQ:QQ[k]=(x,c);break
  y,b=QQ[k];x^=y;c^=b
 assert x
M=mask(QQ)
def red(x):
 c=0;n=x&M
 while n:
  j=n.bit_length()-1;y,b=QQ[j];x^=y;c^=b;n=x&M
 return x,c
H0={};processed=0;t0=time.monotonic();done=True
for i,(u,v,x) in enumerate(A):
 if time.monotonic()-t0>a.seconds:done=False;break
 for w,z,y in A[i+1:]:
  if u==w or v==z:continue
  processed+=1;c=x^y
  for p0,q0 in [((u,v^z),(u^w,z)),((u^w,v),(w,v^z))]:
   q,b=red(pair(*p0))
   if not q:continue
   if q not in H0:
    H0[q]=[b,c,[p0,q0]]
   else:
    H0[q][1]|=c|(b^H0[q][0])
L=[];stats=collections.Counter();cache={}
for q,(c,used,example) in H0.items():
 U=mask(set(roots[i]for i in bits(used)))
 if U not in cache:
  J=[j for i in bits(U)for j in G[E[i]]]
  touched=sorted(j for j in J if j<n);ext=[j-n for j in J if j>=n]
  R0=rank(F0[j]for j in touched);gain=len(touched)-R0
  C0=sum(any(j>=n for j in G[E[i]])for i in bits(U))
  cache[U]=(touched,ext,R0,gain,C0)
 touched,ext,R0,gain,C0=cache[U]
 stats[C0,gain]+=1
 if C0<1 or gain<2:continue
 L.append(dict(new_grade=hex(q),raw_footprint=touched,existing_grade_footprint=ext,raw_slots=len(touched),
  target_output_rank=R0,original_deficit=gain,merged_existing_exterior_components=C0,
  exemplar=[[str(x)for x in v]for v in example]))
L.sort(key=lambda t:(-t['merged_existing_exterior_components'],-t['original_deficit'],-len(t['existing_grade_footprint']),t['raw_slots'],t['new_grade']))
out=[];seen=set()
for U in L:
 k=tuple(U['raw_footprint'])
 if k in seen:continue
 seen.add(k);out.append(U)
 if len(out)==a.take:break
print(a.axis,'ranktwo chords',processed,'quotient grades',len(H0),'complete',done,'spectrum',sorted(stats.items())[-12:],
 'best',[(t['merged_existing_exterior_components'],t['raw_slots'],t['original_deficit'])for t in out[:12]],flush=True)
with open(f'FMM-A768-extra-grade-bridge-axis{a.axis}.json','x')as file:json.dump(dict(axis=a.axis,complete=done,processed=processed,grades=len(H0),candidates=out),file,indent=2);file.write('\n')
