"""Independent exact augmented-cover solver: affine column kernel and cardinality (CaDiCaL)."""
import json,itertools,collections,argparse,sys,time
from pathlib import Path
sys.path.insert(0,'../astra-F/sat-local/vendor')
from pysat.solvers import Cadical195
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--seed',type=int,default=2);p.add_argument('--source');p.add_argument('--label',default='extended')
p.add_argument('--conflicts',type=int,default=280000);a=p.parse_args()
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
 B={};K=[];P=[]
 for j,w in enumerate(V):
  t=1<<j
  while w:
   k=w.bit_length()-1
   if k not in B:B[k]=(w,t);P.append(j);break
   u,c=B[k];w^=u;t^=c
  if not w:K.append(t)
 return B,K,P
def red(x,B):
 c=0
 while x:
  k=x.bit_length()-1
  if k not in B:return x,c
  y,b=B[k];x^=y;c^=b
 return 0,c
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
out=[];t0=time.monotonic();found=None
for comp in sorted(G.values(),key=lambda z:-len(z)):
 k=sum(i>=n for i in comp)
 if not k:continue
 h=[i for i in comp if i<n];S=set(h);m=len(comp);v=len(h);D0=mask(comp);co={i:j for j,i in enumerate(comp)}
 J=[(x,y,mask(co[i]for i in bits(c)))for x,y,c in A if c&D0]
 free=[T0[i][a.axis]if i<n else 0 for i in comp]
 Y=[mask(i for i,z in enumerate(free)if z>>j&1)for j in range(D[a.axis])]
 B,K,piv=basis([w for u,ww,w in J]);assert len(B)==m
 A0,U0,P0=basis(Y);r=len(P0)
 if r>=v:
  out.append(dict(original=h,component_dim=m,external=k,target_rank=r,status='trivial'));continue
 Y0=[Y[i]for i in P0];Y1=[[P0.index(j)for j in bits(red(x,A0)[1])]for x in Y];assert all(xsum(Y0[i]for i in w)==x for x,w in zip(Y,Y1))
 P=[red(x,B)[1]for x in Y0];N=0;L=[]
 def fresh():
  global N
  N+=1;return N
 def parity(V,target):
  G=list(V)
  if not G:
   if target:L.append([])
   return
  while len(G)>1:
   X=[]
   for i in range(0,len(G)-1,2):
    x,y=G[i:i+2];z=fresh();L.extend([[x,y,-z],[-x,-y,-z],[x,-y,z],[-x,y,z]]);X.append(z)
   if len(G)%2:X.append(G[-1])
   G=X
  L.append([G[0]if target else -G[0]])
 C=[[fresh()for _ in range(r)]for _ in J]
 V=[[fresh()for _ in range(r)]for _ in K]
 K0=[[]for _ in J]
 for i,x in enumerate(K):
  for j in bits(x):K0[j].append(i)
 W=[fresh()for _ in J]
 for i,x in enumerate(C):
  L.extend([[-j,W[i]]for j in x]);L.append([-W[i],*x])
  for j,y in enumerate(x):
   b=P[j]>>i&1
   parity([y,*[V[t][j]for t in K0[i]]],b)
 # Upper-bound sequential cardinality, exact support witness.
 Z={}
 for i,x in enumerate(W,1):
  for j in range(1,min(v,i)+1):
   q=fresh();Z[i,j]=q;p0=Z.get((i-1,j));p1=Z.get((i-1,j-1))
   if p0:L.append([-p0,q])
   if j==1:L.append([-x,q])
   elif p1:L.append([-x,-p1,q])
 L.append([-Z[len(W),v]])
 stem=f'FMM-A771-767-{a.label}-cover-affine-kernel-free{a.axis}-component{m}-n{v}'
 with open(stem+'.cnf','x')as file:
  print('p cnf',N,len(L),file=file)
  for z in L:print(*z,0,file=file)
 with Cadical195(bootstrap_with=L)as solver:
  solver.conf_budget(a.conflicts);sat=solver.solve_limited();stats=solver.accum_stats();model=solver.get_model()if sat else None
 if sat:
  U={x for x in model if x>0}
  support=[i for i,x in enumerate(W)if x in U];assert len(support)<v
  for i,t in enumerate(Y0):assert xsum(J[j][2]for j in support if C[j][i]in U)==t
  terms=[V for i,V in enumerate(T0)if i not in S]
  for i in support:
   u0,v0,_=J[i];z=mask(t for t,L0 in enumerate(Y1)if sum(C[i][j]in U for j in L0)%2)
   t0=[0]*3;t0[s]=u0;t0[t]=v0;t0[a.axis]=z
   if z:terms.append(t0)
  truth={(7*i+k0,9*k0+j,7*j+i)for i,k0,j in itertools.product(range(7),range(7),range(9))}
  W0=set()
  for t0 in terms:W0.symmetric_difference_update(itertools.product(*[list(bits(w))for w in t0]))
  assert W0==truth and len(terms)<=312
  T1=dict(n=O['n'],m=len(terms))
  for j,k0 in enumerate('uvw'):T1[k0]=[[int(v0[j]>>i&1)for i in range(D[j])]for v0 in terms]
  with open(stem+f'-F2-exact{len(terms)}.json','x')as file:json.dump(T1,file,separators=(',',':'));file.write('\n')
  found=len(terms)
 print(a.axis,'component',m,'external',k,'target rank',r,'atoms',len(J),sat,'conflicts',stats['conflicts'],flush=True)
 out.append(dict(original=h,component_dim=m,external=k,target_rank=r,atoms=len(J),status=sat,stats=stats))
 if found:break
print('RESULT',a.axis,'grade span',len(F['grade_basis']),'atoms',len(A),'exact rank',found,flush=True)
with open(f'FMM-A771-767-{a.label}-independent-full-grade-cover-axis{a.axis}.json','x')as file:json.dump(dict(axis=a.axis,grade_span=len(F['grade_basis']),all_atoms=len(A),result=out,exact_rank=found),file,indent=2);file.write('\n')
