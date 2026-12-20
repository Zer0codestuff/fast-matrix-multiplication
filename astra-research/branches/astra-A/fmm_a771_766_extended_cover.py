"""Minimum paid cover in the entire saturated grade extension, by quotient subspace flags."""
import json,itertools,collections,argparse,time
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--seed',type=int,default=2);p.add_argument('--source');p.add_argument('--label',default='extended')
p.add_argument('--seconds',type=int,default=85);p.add_argument('--max-tests',type=int,default=800000);a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));s,t=[i for i in range(3)if i!=a.axis]
F=json.load(open(a.source or f'FMM-A765-full-critical-grade-span-axis{a.axis}-seed{a.seed}.json'));assert F['status']=='unsatisfiable'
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
def basis(V):
 B={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=v;break
   v^=B[i]
 return B
def red(x,B):
 for k,v in sorted(B.items(),reverse=True):
  if x>>k&1:x^=v
 return x
T0=list(zip(*(list(map(bt,O[p]))for p in 'uvw')));R=[pair(v[s],v[t])for v in T0]+[int(x,16)for x in F['grade_basis']]
A=[tuple(map(int,t))for t in F['known_atoms']+F['new_atoms']]
assert all(pair(u,v)==xsum(R[i]for i in bits(x))for u,v,x in A)
P=list(range(len(R)))
def root(i):
 while P[i]!=i:i=P[i]
 return i
for u,v,x in A:
 H=list(bits(x));r=root(H[0])
 for j in H[1:]:P[root(j)]=r
G=collections.defaultdict(list)
for i in range(len(R)):G[root(i)].append(i)
out=[];t0=time.monotonic();tests=0;found=None
for comp in sorted(G.values(),key=lambda z:-len(z)):
 k=sum(i>=n for i in comp)
 if not k:continue
 h=[i for i in comp if i<n];S=set(h);m=len(comp);v=len(h);D0=mask(comp);co={i:j for j,i in enumerate(comp)}
 J=[(x,y,mask(co[i]for i in bits(c)))for x,y,c in A if c&D0]
 assert all(len(list(bits(x)))==len(list(bits(A0[2])))for x,A0 in []) # support component closed by DSU
 free=[T0[i][a.axis]if i<n else 0 for i in comp]
 Y=basis(mask(i for i,z in enumerate(free)if z>>j&1)for j in range(D[a.axis]))
 q=v-1-len(Y);r=len(Y);G0=collections.defaultdict(list)
 for i,(u,vv,x) in enumerate(J):G0[red(x,Y)].append(i)
 V=sorted(set(G0)-{0});start=tests;stamp='complete';H0=set();ans=None
 def candidate(F):
  idx=[i for v in F for i in G0.get(v,[])]
  if len(idx)<r:return None
  B={}
  for i in idx:
   x=J[i][2];c=1<<i
   while x:
    j=x.bit_length()-1
    if j not in B:B[j]=x,c;break
    u,v=B[j];x^=u;c^=v
  C=collections.Counter()
  for j in range(D[a.axis]):
   z=mask(i for i,t in enumerate(free)if t>>j&1);c=0
   while z:
    g=z.bit_length()-1
    if g not in B:return None
    x,y=B[g];z^=x;c^=y
   for i in bits(c):C[i]|=1<<j
  assert len(C)<=v-1
  return C
 def rec(i,F0,k):
  global tests
  nonlocal_dummy=0
  if time.monotonic()-t0>a.seconds or tests>=a.max_tests:return 'incomplete',None
  if F0 in H0:return 'complete',None
  H0.add(F0);tests+=1
  Z=candidate(F0)
  if Z is not None:return 'positive',Z
  if k==q:return 'complete',None
  for j in range(len(V)):
   x=V[j]
   if x in F0:continue
   F1=frozenset(F0|{x^y for y in F0})
   label,Z=rec(j+1,F1,k+1)
   if label!='complete':return label,Z
  return 'complete',None
 if q>=0:stamp,ans=rec(0,frozenset([0]),0)
 if ans is not None:
  terms=[V for i,V in enumerate(T0)if i not in S]
  for j,u0 in ans.items():
   x,y,_=J[j];V=[0]*3;V[s]=x;V[t]=y;V[a.axis]=u0;terms.append(V)
  truth={(7*i+k,9*k+j,7*j+i)for i,k,j in itertools.product(range(7),range(7),range(9))}
  W=set()
  for v0 in terms:W.symmetric_difference_update(itertools.product(*[list(bits(w))for w in v0]))
  assert W==truth and len(terms)<=312
  T1=dict(n=O['n'],m=len(terms))
  for j,k0 in enumerate('uvw'):T1[k0]=[[int(v0[j]>>i&1)for i in range(D[j])]for v0 in terms]
  with open(f'FMM-A771-766-{a.label}-full-critical-grade-span-free{a.axis}-F2-exact{len(terms)}.json','x')as file:json.dump(T1,file,separators=(',',':'));file.write('\n')
  found=len(terms)
 print(a.axis,'component',m,'external',k,'target rank',r,'quotient budget',q,'label classes',len(V),'tests',tests-start,stamp,flush=True)
 out.append(dict(original=h,component_dim=m,external=k,target_rank=r,quotient_budget=q,label_classes=len(V),tests=tests-start,status=stamp))
 if found or stamp=='incomplete':break
print('RESULT',a.axis,'grade span',len(F['grade_basis']),'atoms',len(A),'tests',tests,'rank',found,flush=True)
with open(f'FMM-A771-766-{a.label}-full-critical-grade-span-cover-axis{a.axis}.json','x')as file:json.dump(dict(axis=a.axis,grade_span=len(F['grade_basis']),all_atoms=len(A),result=out,exact_rank=found),file,indent=2);file.write('\n')
