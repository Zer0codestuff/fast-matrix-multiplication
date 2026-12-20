"""Complete fixed-coset cover via dual hyperplanes, allows arbitrary helper count."""
import argparse,collections,itertools,json,time
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--seconds',type=int,default=80);p.add_argument('--tests',type=int,default=500000);a=p.parse_args()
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
def basis(V):
 B={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=v;break
   v^=B[i]
 return B
def kern(V):
 B={};K=[]
 for j,w in enumerate(V):
  t=1<<j
  while w:
   k=w.bit_length()-1
   if k not in B:B[k]=(w,t);break
   z,c=B[k];w^=z;t^=c
  if not w:K.append(t)
 return K
def red(x,B):
 for k,v in sorted(B.items(),reverse=True):
  if x>>k&1:x^=v
 return x
def benumerate(L,k):
 # Reduced echelon generators, least significant pivot policy avoids all GL_k duplicates.
 n=len(L)
 for piv in itertools.combinations(range(n),k):
  choices=[[i for i in range(j+1,n)if i not in piv]for j in piv]
  for vals in itertools.product(*(range(1<<len(q))for q in choices)):
   rows=[(1<<j)|mask(q[i]for i in bits(v))for j,q,v in zip(piv,choices,vals)]
   yield [xsum(L[i]for i in bits(w))for w in rows]
T0=list(zip(*(list(map(bt,O[p]))for p in 'uvw')));R=[pair(v[s],v[t])for v in T0];n=len(R)
A=[]
for V in P0['verified_solutions']:
 u,v=mask(V['first']),mask(V['second']);h=mask(V['anchors'])
 assert pair(u,v)==xsum(R[i]for i in bits(h))
 A.append((u,v,h))
start=time.monotonic()
def case(cosets,basis_cosets,tag):
 # Each item is (physical atom, coordinate representation). The last coordinates record independent exterior grades.
 if not all(c['status']=='unsatisfiable'for c in cosets):return dict(tag=tag,status='incomplete affine dictionary')
 k0=len(basis_cosets);H0=A.copy()
 for c in cosets:
  q=int(c['coset_hex'],16);coord=next(b for b in range(1,1<<k0)if xsum(basis_cosets[i]for i in bits(b))==q)
  for u,v,h in c['atoms']:
   u,v,h=map(int,(u,v,h));assert pair(u,v)==xsum(R[i]for i in bits(h))^q
   H0.append((u,v,h|(coord<<n)))
 P=list(range(n+k0))
 def root(x):
  while P[x]!=x:x=P[x]
  return x
 for u,v,x in H0:
  g=list(bits(x));r=root(g[0])
  for i in g[1:]:P[root(i)]=r
 G=collections.defaultdict(list)
 for i in range(n+k0):G[root(i)].append(i)
 O0=[];ntests=0;found=None
 for U in G.values():
  kk=sum(i>=n for i in U)
  if not kk:continue # A739 covers all raw singleton/merged components without exterior atoms.
  m=len(U);original=[j for j in U if j<n];slots=len(original);B0=mask(U)
  atoms=[(u,v,x)for u,v,x in H0 if x&B0];assert all(x&B0==x for _,_,x in atoms)
  M={u:j for j,u in enumerate(U)}
  W=[mask(M[i]for i in bits(x))for u,v,x in atoms]
  free=[T0[i][a.axis]if i<n else 0 for i in U]
  Y=basis(mask(i for i,z in enumerate(free)if z>>j&1)for j in range(D[a.axis]))
  K=kern(free);assert len(K)+len(Y)==m
  codim=kk+1;tests=0;cache=set();status='complete'
  for P0 in benumerate(K,codim):
   tests+=1
   if tests+ntests>a.tests or time.monotonic()-start>a.seconds:status='incomplete coverage';break
   allowed=mask(i for i,x in enumerate(W)if all((p&x).bit_count()%2==0 for p in P0))
   if allowed.bit_count()<len(Y)or allowed in cache:continue
   cache.add(allowed)
   B=basis(W[j]for j in bits(allowed))
   if any(red(x,B)for x in Y.values()):continue
   assert len(B)<=slots-1
   # Reconstruct a real basis and the output coefficient for each selected dyad.
   paid={}
   for j in bits(allowed):
    x=W[j];c=1<<j
    while x:
     r=x.bit_length()-1
     if r not in paid:paid[r]=(x,c);break
     y,z=paid[r];x^=y;c^=z
   V=collections.Counter()
   for i in range(D[a.axis]):
    x=mask(j for j,z in enumerate(free)if z>>i&1);c=0
    while x:
     j=x.bit_length()-1;y,b=paid[j];x^=y;c^=b
    for j in bits(c):V[j]|=1<<i
   terms=[t for i,t in enumerate(T0)if i not in original]
   for j,x in V.items():
    u,v,_=atoms[j];t0=[0]*3;t0[s]=u;t0[t]=v;t0[a.axis]=x;terms.append(t0)
   truth={(7*i+k,9*k+j,7*j+i)for i,k,j in itertools.product(range(7),range(7),range(9))}
   W0=set()
   for t0 in terms:W0.symmetric_difference_update(itertools.product(*[list(bits(w))for w in t0]))
   assert W0==truth and len(terms)<=312
   T1=dict(n=O['n'],m=len(terms))
   for i,s0 in enumerate('uvw'):T1[s0]=[[int(v[i]>>j&1)for j in range(D[i])]for v in terms]
   with open(f'FMM-A764-two-coset-extension-free{a.axis}-case{tag}-F2-exact{len(terms)}.json','x')as file:json.dump(T1,file,separators=(',',':'));file.write('\n')
   status='positive';found=len(terms);break
  O0.append(dict(frozen_component=original,external_dim=kk,component_dim=m,target_rank=len(Y),
   dual_dim=len(K),raw_dictionary=len(atoms),tests=tests,unique_allowed_sets=len(cache),status=status))
  ntests+=tests
  if found:break
 return dict(tag=tag,status='positive'if found else ('incomplete'if any(q['status']!='complete'for q in O0)else 'complete'),components=O0,exact_rank=found)
out=[]
Z0=json.load(open(f'FMM-A763-all-third-cosets-axis{a.axis}.json'))
third={int(c['coset_hex'],16):c for c in Z0['cosets']}
E0={int(c['coset_hex'],16):c for c in F0['cosets']if c['status']=='unsatisfiable'}
for k,(i,j) in enumerate(itertools.combinations(sorted(E0),2)):
 q=i^j
 if q in E0:W=E0[q]
 elif q in third:W=third[q]
 else:W=dict(status='incomplete affine dictionary',coset_hex=hex(q),atoms=[])
 r=case([E0[i],E0[j],W],[i,j],str(k));r.update(base=[hex(i),hex(j)],third=hex(q),third_atoms=len(W.get('atoms',[])));out.append(r)
 print(a.axis,k,r['status'],'third',len(W.get('atoms',[])),[(x['component_dim'],x['target_rank'],x['dual_dim'],x['tests'])for x in r.get('components',[])],flush=True)
 if r['status']=='positive':break
with open(f'FMM-A764-complete-two-coset-three-grades-free{a.axis}.json','x')as file:json.dump(out,file,indent=2);file.write('\n')
