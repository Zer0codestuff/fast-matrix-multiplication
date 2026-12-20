"""Simultaneous two-slice affine pencil test for every literal rank-two four-helper family."""
import argparse,collections,itertools,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--paid',type=int,default=3);p.add_argument('--members',nargs='*',type=int);p.add_argument('--filter-json')
p.add_argument('--seconds',type=int,default=110);p.add_argument('--seed',type=int,default=2);p.add_argument('--maxsol',type=int,default=1)
a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));r=a.paid;Z='uvw'[a.axis]
k,l=[i for i in range(3)if i!=a.axis];u,v='uvw'[k],'uvw'[l];d,e=len(O[u][0]),len(O[v][0]);L=[];X=[];N=0
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def pair(u,v):return sum(v<<(i*e)for i in bits(u))
def xsum(G):
 x=0
 for u in G:x^=u
 return x
g=collections.defaultdict(list);hz=[bt(v)for v in O[Z]]
for i,v0 in enumerate(hz):assert v0;g[v0].append(i)
planes={}
for x,y in itertools.combinations(sorted(g),2):
 z=tuple(sorted([x,y,x^y]))
 if z in planes:continue
 planes[z]=True
opts=[]
for (x,y,z) in sorted(planes):
 h=sorted(g.get(x,[])+g.get(y,[])+g.get(z,[]))
 if len(h)<4:continue
 tr={x:1,y:2,z:3}
 for U in itertools.combinations(h,4):
  s=tuple(tr[hz[j]]for j in U)
  if len(set(s))>=2:opts.append((U,s,x,y))
if a.members:opts=[q for q in opts if list(q[0])==sorted(a.members)]
if a.filter_json:
 W={tuple(x['affected'])for x in json.load(open(a.filter_json))['solutions']}
 opts=[q for q in opts if q[0]in W]
assert opts
def fresh():
 global N
 N+=1;return N
def AND(x,y):
 z=fresh();L.extend([[-z,x],[-z,y],[z,-x,-y]]);return z
def parity(V):
 z=fresh();X.append([-z,*V]);return z
n=len(O[u]);assert n==313;ni=2
U=[[fresh()for _ in range(d)]for _ in range(r)];V=[[fresh()for _ in range(e)]for _ in range(r)]
A=[[fresh()for _ in range(ni)]for _ in range(r)];N0=N
C=[[fresh()for _ in range(n)]for j in range(ni)];J=[];E=collections.defaultdict(list);R=[]
for U0,S,x,y in opts:
 w=fresh();J.append(w)
 for h,b in zip(U0,S):
  for j in range(2):L.append([-w,C[j][h]if b>>j&1 else -C[j][h]])
L.append(J)
for h in range(n):
 x,y=bt(O[u][h]),bt(O[v][h]);R.append(pair(x,y))
 for i,j in itertools.product(bits(x),bits(y)):E[i,j].append(h)
for i,j in itertools.product(range(d),range(e)):
 W=[AND(U[t][i],V[t][j])for t in range(r)]
 for k0 in range(ni):
  P=[AND(w,A[t][k0])for t,w in enumerate(W)]+[C[k0][h]for h in E[i,j]]
  X.append([-P[0],*P[1:]])
# Symmetry break only ordered first factors; includes smaller ranks.
for i in range(1,r):
 P=fresh();L.append([P]);B=[]
 for x,y in zip(U[i-1][::-1],U[i][::-1]):
  B.append(AND(P,AND(-x,y)));P=AND(P,-parity([x,y]))
 L.append(B+[P])
stem=f'FMM-A729-four-to-three-free{a.axis}-r{r}-seed{a.seed}'+('H'+'-'.join(map(str,a.members))if a.members else ('-filtered'if a.filter_json else ''));f=Path(stem)
with f.with_suffix('.xcnf').open('x')as file:
 print('p cnf',N,len(L)+len(X),file=file)
 for z in L:print(*z,0,file=file)
 for z in X:print('x'+str(z[0]),*z[1:],0,file=file)
cmd=['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(a.seconds),'--random',str(a.seed),'--verb','0','--sampling',','.join(map(str,range(1,N0+ni*n+1))),'--onlysampling','--maxsol',str(a.maxsol),str(f.with_suffix('.xcnf'))]
try:
 zz=subprocess.run(cmd,capture_output=True,text=True,timeout=a.seconds+10);text=zz.stdout+zz.stderr
except subprocess.TimeoutExpired as e:text=(e.stdout or b'').decode()+'\nTIMEOUT\n'
with f.with_suffix('.log').open('x')as file:file.write(text)
model=[];out=[];status='incomplete'
for line in text.splitlines():
 if line in ('s UNSATISFIABLE','s SATISFIABLE','s UNKNOWN'):status=line[2:].lower()
 if not line.startswith('v '):continue
 model.extend(map(int,line.split()[1:]))
 if len(model)!=N0+ni*n+1 or model[-1]:continue
 B0=set(x for x in model if x>0);model=[]
 X0,Y0=[[mask(i for i,j in enumerate(W)if j in B0)for W in Z]for Z in [U,V]]
 Z0=[mask(j for j,x in enumerate(W)if x in B0)for W in A]
 H=[mask(j for j in range(ni)if C[j][h]in B0)for h in range(n)]
 roots=[(U0,S,x,y)for U0,S,x,y in opts if tuple(H[j]for j in U0)==S]
 assert roots and all(xsum(R[h]for h in range(n)if H[h]>>j&1)==xsum(pair(x,y)for x,y,z in zip(X0,Y0,Z0)if z>>j&1)for j in range(ni))
 for T0,S,x,y in roots:
  z=[0,x,y,x^y];terms=[]
  for h in range(n):
   if h in T0:continue
   Q0=[bt(O[p][h])for p in 'uvw'];Q0[a.axis]^=z[H[h]]
   if all(Q0):terms.append(Q0)
  for X1,Y1,J1 in zip(X0,Y0,Z0):
   if not X1 or not Y1 or not J1:continue
   Q0=[0]*3;Q0[a.axis]=z[J1];Q0[k]=X1;Q0[l]=Y1;terms.append(Q0)
  truth={(7*i+k0,9*k0+j,7*j+i)for i,k0,j in itertools.product(range(7),range(7),range(9))}
  out0=set()
  for T1 in terms:out0.symmetric_difference_update(itertools.product(*[list(bits(w))for w in T1]))
  assert out0==truth
  out.append(dict(first=[list(bits(x))for x in X0],second=[list(bits(x))for x in Y0],new_free_patterns=Z0,
    frozen_anchor_update_patterns=H,removed=T0,removed_patterns=S,exact_global_rank=len(terms)))
  if len(terms)<313:
   D=dict(n=O['n'],m=len(terms))
   for i,s in enumerate('uvw'):D[s]=[[int(x[i]>>j&1)for j in range(len(O[s][0]))]for x in terms]
   with open(stem+f'-F2-exact{len(terms)}-w{len(out)}.json','x')as file:json.dump(D,file,separators=(',',':'));file.write('\n')
print(a.axis,'target families',len(opts),'tested paid',r,status,'solutions',len(out),'exact ranks',[q['exact_global_rank']for q in out],flush=True)
with f.with_suffix('.json').open('x')as file:json.dump(dict(status=status,axis=a.axis,families=len(opts),paid=r,solutions=out),file,indent=2);file.write('\n')
