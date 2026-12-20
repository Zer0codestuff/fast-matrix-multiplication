"""Generate external rank-one coset triples from all rank-two chords of the complete raw dictionary."""
import json,itertools,collections,argparse,time
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--seconds',type=int,default=80);p.add_argument('--triple-cap',type=int,default=400000);a=p.parse_args()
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
def matches(x,y):
 P=[collections.defaultdict(list)for _ in range(4)]
 for i in bits(x|y):
  k=(x>>i&1)+2*(y>>i&1)
  P[k][T0[i][a.axis]].append(i)
 for a0,b0 in [(1,2),(1,3),(2,3)]:
  for u in P[a0]:
   for v in P[b0]:
    if u==v:continue
    V=[0,0,0,0];V[a0]=u;V[b0]=v;V[a0^b0]=u^v
    H=list(itertools.chain.from_iterable(P[t].get(V[t],[])for t in range(1,4)))
    if len(H)>=4:yield H,V
def keep(H,V,A0):
 U0=set(H);a,b,c=[v for u,v in A0]
 x=a^c;y=b^c;zv=[0,V[1],V[2],V[3]]
 W=[]
 for i,p in enumerate(T0):
  if i in U0:continue
  p=list(p);q=(x>>i&1)+2*(y>>i&1);p[a.axis]^=zv[q]
  if all(p):W.append(p)
 for i,(p,c) in enumerate(A0,1):
  u,v=p;z=[0]*3;z[s]=u;z[t]=v;z[a.axis]=zv[i]
  W.append(z)
 truth={(7*i+k,9*k+j,7*j+i)for i,k,j in itertools.product(range(7),range(7),range(9))}
 S=set()
 for p in W:S.symmetric_difference_update(itertools.product(*[list(bits(i))for i in p]))
 assert S==truth and len(W)<=312
 V=dict(n=O['n'],m=len(W))
 for i,k in enumerate('uvw'):V[k]=[[int(v[i]>>j&1)for j in range(D[i])]for v in W]
 with open(f'FMM-A748-chord-coset-free{a.axis}-F2-exact{len(W)}.json','x')as file:json.dump(V,file,separators=(',',':'));file.write('\n')
 return len(W)
count=0;sup=0;found=[];hist=collections.Counter();stop=False
for q,atoms in sorted(G.items(),key=lambda z:-len(z[1])):
 if len(atoms)<3:break
 for P in itertools.combinations(atoms.items(),3):
  if count>=a.triple_cap or time.monotonic()-t0>a.seconds:stop=True;break
  count+=1
  _,x=P[0];_,y=P[1];_,z=P[2];hist[(x^y|x^z).bit_count()]+=1
  for H,V in matches(x^z,y^z):
   R0=keep(H,V,P);found.append(dict(removed=H,rank=R0,coset=hex(q),external_dyads=[[str(x),str(y)]for (x,y),_ in P]))
   print('FOUND',a.axis,H,R0,flush=True);stop=True;break
  if found:break
 if stop:break
print('triples',count,'possible witness',len(found),'stopped',stop,'highest support widths',sorted(hist.items())[-10:],flush=True)
with open(f'FMM-A748-chord-coset-free{a.axis}.json','x')as file:json.dump(dict(axis=a.axis,ranktwo_chords=ch,cosets=len(G),coset_histogram=S,triple_tests=count,stopped=stop,complete_chords=done,findings=found),file,indent=2);file.write('\n')
