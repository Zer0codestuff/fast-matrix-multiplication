"""Combine an irreducible physical rank-two slice with a second rank-two slice to save a product."""
import json,itertools,collections,argparse,time
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('irreducible_source');p.add_argument('--seconds',type=int,default=80)
a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));s,t=[i for i in range(3)if i!=a.axis]
P0=json.load(open(f'FMM-A735-full-physical-raw-rankone-axis{a.axis}-min1-seed2.json'));assert P0['status']=='unsatisfiable'
N0=json.load(open(a.irreducible_source));assert N0['profile'][1]==a.axis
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
T0=list(zip(*(list(map(bt,O[p]))for p in 'uvw')));R=[pair(v[s],v[t])for v in T0];Z=[U[a.axis]for U in T0]
A=[]
for V in P0['verified_solutions']:
 u,v=mask(V['first']),mask(V['second']);h=mask(V['anchors'])
 assert pair(u,v)==xsum(R[i]for i in bits(h))
 A.append((u,v,h))
B={}
def good(x):
 W=collections.Counter(Z[i]for i in bits(x))
 return max(W.values(),default=0)>=2
for i,(u,v,x) in enumerate(A):
 for w,z,y in A[i+1:]:
  if u==w or v==z:continue
  b=x^y
  if b not in B and good(b):B[b]=[(u,v),(w,z)]
new={}
for M in N0['solutions']:
 b=mask(M['anchor_support'])
 p0=[(mask(x),mask(y))for x,y in zip(M['first'],M['second'])]
 assert xsum(pair(x,y)for x,y in p0)==xsum(R[i]for i in bits(b)) and b not in B
 if good(b):new[b]=p0
B.update(new)
def F(c):
 D=collections.defaultdict(list)
 for i in bits(c):D[Z[i]].append(i)
 return D
E=collections.defaultdict(list);counts={}
for c in B:
 G=F(c);counts[c]=G
 for z,Q in G.items():
  for i in Q:
   for zz,W in G.items():
    if zz==z:continue
    E[i,zz].append(c)
t0=time.monotonic();tests=0;pruned=0;seen=set();found=[];timed=False
def checked_rebuild(H,x,y,z1,z2):
 W=[];zv=[0,z1,z2,z1^z2]
 for i,p in enumerate(T0):
  if i in H:continue
  p=list(p);q=(x>>i&1)+2*(y>>i&1);p[a.axis]^=zv[q]
  if all(p):W.append(p)
 for i,c in enumerate([x,y],1):
  for u,v in B[c]:
   z=[0]*3;z[s]=u;z[t]=v;z[a.axis]=zv[i]
   assert all(z);W.append(z)
 truth={(7*i+k,9*k+j,7*j+i)for i,k,j in itertools.product(range(7),range(7),range(9))}
 S=set()
 for p in W:S.symmetric_difference_update(itertools.product(*[list(bits(i))for i in p]))
 assert S==truth and len(W)<=312
 V=dict(n=O['n'],m=len(W))
 for i,k in enumerate('uvw'):V[k]=[[int(v[i]>>j&1)for j in range(D[i])]for v in W]
 with open(f'FMM-A754-two-rank2-five-helper-free{a.axis}-F2-exact{len(W)}.json','x')as file:json.dump(V,file,separators=(',',':'));file.write('\n')
 return len(W)
for x in new:
 if time.monotonic()-t0>a.seconds:timed=True;break
 G=counts[x]
 for zh,H0 in G.items():
  for z1,H1 in G.items():
   if z1==zh:continue
   z2=zh^z1
   for h in H0:
    for y in E.get((h,z2),()):
     if y==x:continue
     Y=counts[y]
     if len(H1)+len(Y[z2])+min(len(H0),len(Y[zh]))<5:pruned+=1;continue
     v=(x,y,z1,z2)
     if v in seen:continue
     seen.add(v);tests+=1
     A0=[i for i in H1 if not y>>i&1];B0=[i for i in Y[z2]if not x>>i&1];C0=[i for i in H0 if y>>i&1]
     if not all([A0,B0,C0]):continue
     H=sorted(set(A0+B0+C0))
     if len(H)<5:continue
     r=checked_rebuild(H,x,y,z1,z2);found.append(dict(helpers=H,rank=r,first_support=list(bits(x)),second_support=list(bits(y))))
     print('FOUND',a.axis,H,r,flush=True);break
    if found:break
   if found:break
  if found:break
 if found:break
print(a.axis,'new physical rank2',len(N0['solutions']),'with repeat',len(new),'split or supplied with repeat',len(B),'viable pattern tests',tests,'pruned',pruned,'timedout',timed,'found',len(found),flush=True)
with open(f'FMM-A754-two-rank2-five-helper-free{a.axis}.json','x')as file:json.dump(dict(axis=a.axis,irreducible_sample=len(N0['solutions']),irreducible_repeat=len(new),split_or_known=len(B),tests=tests,timebound=timed,findings=found),file,indent=2);file.write('\n')
