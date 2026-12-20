"""Exact affine minrank for a common literal free factor in the full 313 paired span."""
import argparse,collections,itertools,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('members',nargs='+',type=int)
p.add_argument('--rank',type=int,default=0);p.add_argument('--seconds',type=int,default=95);p.add_argument('--seed',type=int,default=2);p.add_argument('--maxsol',type=int,default=1)
a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));r=a.rank or len(a.members)-1;Z='uvw'[a.axis]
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
def fresh():
 global N
 N+=1;return N
def AND(x,y):
 z=fresh();L.extend([[-z,x],[-z,y],[z,-x,-y]]);return z
def parity(V):
 z=fresh();X.append([-z,*V]);return z
n=len(O[u]);assert n==313;z0=bt(O[Z][a.members[0]])
assert all(bt(O[Z][i])==z0 for i in a.members)
U=[[fresh()for _ in range(d)]for _ in range(r)];V=[[fresh()for _ in range(e)]for _ in range(r)];N0=N
C=[fresh()for _ in range(n)];E=collections.defaultdict(list);R=[]
for h in range(n):
 x,y=bt(O[u][h]),bt(O[v][h]);R.append(pair(x,y))
 for i,j in itertools.product(bits(x),bits(y)):E[i,j].append(C[h])
for h in a.members:L.append([C[h]])
for i,j in itertools.product(range(d),range(e)):
 W=[AND(U[t][i],V[t][j])for t in range(r)]+E[i,j]
 X.append([-W[0],*W[1:]])
# Symmetry break only the ordered first factors; weak order allows zero and all smaller ranks.
for i in range(1,r):
 P=fresh();L.append([P]);B=[]
 for x,y in zip(U[i-1][::-1],U[i][::-1]):
  B.append(AND(P,AND(-x,y)));P=AND(P,-parity([x,y]))
 L.append(B+[P])
stem=f'FMM-A728-common-free{a.axis}-group{"-".join(map(str,a.members))}-r{r}-seed{a.seed}';f=Path(stem)
with f.with_suffix('.xcnf').open('x')as file:
 print('p cnf',N,len(L)+len(X),file=file)
 for z in L:print(*z,0,file=file)
 for z in X:print('x'+str(z[0]),*z[1:],0,file=file)
cmd=['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(a.seconds),'--random',str(a.seed),'--verb','0','--sampling',','.join(map(str,range(1,N0+n+1))),'--onlysampling','--maxsol',str(a.maxsol),str(f.with_suffix('.xcnf'))]
try:
 z=subprocess.run(cmd,capture_output=True,text=True,timeout=a.seconds+10);text=z.stdout+z.stderr
except subprocess.TimeoutExpired as e:text=(e.stdout or b'').decode()+'\nTIMEOUT\n'
with f.with_suffix('.log').open('x')as file:file.write(text)
model=[];out=[];status='incomplete'
for line in text.splitlines():
 l0=line
 if l0 in ('s UNSATISFIABLE','s SATISFIABLE','s UNKNOWN'):status=l0[2:].lower()
 if not l0.startswith('v '):continue
 model.extend(map(int,l0.split()()[1:]))
 if len(model)!=N0+n+1 or model[-1]:continue
 B0=set(x for x in model if x>0);model=[]
 X0,Y0=[[mask(i for i,j in enumerate(W)if j in B0)for W in Z]for Z in [U,V]]
 H=[i for i,v in enumerate(C)if v in B0]
 assert set(a.members)<=set(H)and xsum(R[i]for i in H)==xsum(pair(x,y)for x,y in zip(X0,Y0))
 terms=[]
 for h in range(n):
  if h in a.members:continue
  Q0=[bt(O[p][h])for p in 'uvw']
  if h in H:Q0[a.axis]^=z0
  if all(Q0):terms.append(Q0)
 for x,y in zip(X0,Y0):
  if not x or not y:continue
  Q0=[0]*3;Q0[a.axis]=z0;Q0[k]=x;Q0[l]=y;terms.append(Q0)
 truth={(7*i+k,9*k+j,7*j+i)for i,k,j in itertools.product(range(7),range(7),range(9))}
 out0=set()
 for T0 in terms:out0.symmetric_difference_update(itertools.product(*[list(bits(v))for v in T0]))
 assert out0==truth
 out.append(dict(first=[list(bits(x))for x in X0],second=[list(bits(x))for x in Y0],anchor_support=H,exact_global_rank=len(terms)))
 if len(terms)<313:
  D=dict(n=O['n'],m=len(terms))
  for i,s in enumerate('uvw'):D[s]=[[int(x[i]>>j&1)for j in range(len(O[s][0]))]for x in terms]
  with open(stem+f'-F2-exact{len(terms)}-w{len(out)}.json','x')as z:json.dump(D,z,separators=(',',':'));z.write('\n')
print(a.axis,a.members,'tested rank',r,status,'solutions',len(out),'exact ranks',[q['exact_global_rank']for q in out],flush=True)
with f.with_suffix('.json').open('x')as file:json.dump(dict(status=status,axis=a.axis,members=a.members,rank_test=r,solutions=out),file,indent=2);file.write('\n')
