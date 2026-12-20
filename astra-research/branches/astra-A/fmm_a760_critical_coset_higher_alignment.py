"""Use fully saturated critical cosets for genuine higher-arity free-direction reallocations."""
import argparse,collections,itertools,json,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--seconds',type=int,default=80);p.add_argument('--max-tests',type=int,default=3000000);p.add_argument('--paid-max',type=int,default=6)
a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));s,t=[i for i in range(3)if i!=a.axis]
P0=json.load(open(f'FMM-A735-full-physical-raw-rankone-axis{a.axis}-min1-seed2.json'));assert P0['status']=='unsatisfiable'
F0=json.load(open(f'FMM-A759-critical-coset-axis{a.axis}.json'))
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
A=[]
for V in P0['verified_solutions']:
 u,v=mask(V['first']),mask(V['second']);h=mask(V['anchors'])
 assert pair(u,v)==xsum(R[i]for i in bits(h))
 A.append((u,v,h))
raw=Path('fmm_a749_higher_coset_paid_arity.py').read_text()
exec(raw[raw.index('def solve_maps('):raw.index('def keep(')])
index=collections.defaultdict(set)
for i,(u,v,x) in enumerate(A):
 for j in bits(x):index[j].add(i)
def near(x):
 return set().union(*(index[j]for j in bits(x)))
def keep(H,V,dds,inners):
 M=dds[-1][2];C=[h^M for x,y,h in dds[:-1]]+[h for x,y,h in inners]
 W=[];K=set(H);nz=len(dds)-1
 for i,p in enumerate(T0):
  if i in K:continue
  p=list(p);p[a.axis]^=xsum(V[j]for j,x in enumerate(C)if x>>i&1)
  if all(p):W.append(p)
 zv=V[:nz]+[xsum(V[:nz])]+V[nz:]
 for (u,v,h),z in zip(dds+inners,zv):
  if not z:continue
  q=[0]*3;q[s]=u;q[t]=v;q[a.axis]=z;W.append(q)
 truth={(7*i+k,9*k+j,7*j+i)for i,k,j in itertools.product(range(7),range(7),range(9))}
 S=set()
 for p in W:S.symmetric_difference_update(itertools.product(*[list(bits(i))for i in p]))
 assert S==truth and len(W)<=312
 V=dict(n=O['n'],m=len(W))
 for i,k in enumerate('uvw'):V[k]=[[int(v[i]>>j&1)for j in range(D[i])]for v in W]
 with open(f'FMM-A760-critical-coset-free{a.axis}-F2-exact{len(W)}.json','x')as file:json.dump(V,file,separators=(',',':'));file.write('\n')
 return len(W)
count=collections.Counter();found=[];start=time.monotonic();end=False
rankone={h for _,_,h in A}
for F in F0['cosets']:
 E=[tuple(map(int,Y))for Y in F['atoms']]
 for tau in range(2,min(len(E),a.paid_max)+1):
  for P in itertools.combinations(E,tau):
   K=[h^P[-1][2]for u,v,h in P[:-1]]
   assert all(xsum(R[j]for j in bits(c))==pair(u,v)^pair(P[-1][0],P[-1][1])for c,(u,v,h) in zip(K,P))
   if tau==2 and P[0][2]^P[1][2]in rankone:continue
   K0=0
   for c in K:K0|=c
   near0=near(K0)
   todo=[()]
   if tau+1<=a.paid_max:todo.extend((j,)for j in near0)
   if tau<=3 and tau+2<=a.paid_max:
    for i in near0:
     for j in (near0|near(A[i][2]))-{i}:
      if j<i and j in near0:continue
      todo.append((i,j))
   for g in todo:
    if sum(count.values())>=a.max_tests or time.monotonic()-start>a.seconds:end=True;break
    v=tuple(A[i]for i in g);tag=(tau,len(v))
    count[tag]+=1
    for H,V in matches(K+[k for u,w,k in v]):
     t0=keep(H,V,P,v);found.append(dict(removed=H,rank=t0,paid_external=tau,paid_inside=len(v),coset=F['coset_hex']))
     print('FOUND',a.axis,H,t0,tag,flush=True);end=True;break
    if end:break
   if end:break
  if end:break
 if end:break
print(a.axis,'tests',dict(count),'ended',end,'found',len(found),flush=True)
with open(f'FMM-A760-critical-coset-higher-alignment-free{a.axis}.json','x')as file:json.dump(dict(axis=a.axis,tests=[[*k,v]for k,v in sorted(count.items())],ended=end,findings=found),file,indent=2);file.write('\n')
