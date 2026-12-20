"""Simultaneous pencil search over genuine boundary flips preserving the full raw paired span."""
import argparse,collections,itertools,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--seconds',type=int,default=100);p.add_argument('--seed',type=int,default=2)
a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));r=3;Z='uvw'[a.axis]
k,l=[i for i in range(3)if i!=a.axis];u,v='uvw'[k],'uvw'[l];d,e=len(O[u][0]),len(O[v][0]);L=[];X=[];N=0
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
def pair(u,v):return sum(v<<(i*e)for i in bits(u))
def xsum(G):
 x=0
 for u in G:x^=u
 return x
def add(x,V):
 while x:
  i=x.bit_length()-1
  if i not in V:V[i]=x;return True
  x^=V[i]
 return False
def rank(V):
 B={}
 for v in V:add(v,B)
 return len(B)
T0=list(zip(*(list(map(bt,O[p]))for p in 'uvw')));n=len(T0);assert n==313
R=[pair(v[k],v[l])for v in T0]
QJ=json.load(open(f'FMM-A746-rankone-basis-targets-free{a.axis}.json'));opts=QJ['options'];assert opts
def fresh():
 global N
 N+=1;return N
AB={}
def AND(x,y):
 p=tuple(sorted([x,y]))
 if p[0]==p[1]:return p[0]
 if p in AB:return AB[p]
 z=fresh();L.extend([[-z,x],[-z,y],[z,-x,-y]]);AB[p]=z;return z
def parity(V):
 z=fresh();X.append([-z,*V]);return z
A=[[fresh()for _ in range(d)]for _ in range(r)];B=[[fresh()for _ in range(e)]for _ in range(r)]
Z1=[[fresh(),fresh()]for _ in range(r)];N0=N
C=[[fresh()for _ in range(n)]for j in range(2)]
N1=N;E=collections.defaultdict(list);S=[]
for h in range(n):
 t=T0[h]
 for i,j in itertools.product(bits(t[k]),bits(t[l])):E[i,j].append(h)
PC={}
for V in opts:
 h=V['helpers'];p=V['patterns'];z=fresh();S.append(z)
 for q,b,m in zip(h,p,map(int,V['inverse_masks'])):
  for t in range(2):
   g=C[t][m.bit_length()-1]if m.bit_count()==1 else PC.get((t,m))
   if g is None:g=parity([C[t][h]for h in bits(m)]);PC[t,m]=g
   L.append([-z,g if b>>t&1 else -g])
assert S
L.append(S)
for i,j in itertools.product(range(d),range(e)):
 W=[AND(A[t][i],B[t][j])for t in range(r)]
 for k0 in range(2):
  P=[AND(w,Z1[t][k0])for t,w in enumerate(W)]+[C[k0][h]for h in E[i,j]]
  X.append([-P[0],*P[1:]])
for i in range(1,r):
 P=fresh();L.append([P]);BB=[]
 for x,y in zip(A[i-1][::-1],A[i][::-1]):
  BB.append(AND(P,AND(-x,y)));P=AND(P,-parity([x,y]))
 L.append(BB+[P])
stem=f'FMM-A747-rankone-basis-exchange-pencil-free{a.axis}-seed{a.seed}';f=Path(stem)
with f.with_suffix('.xcnf').open('x')as file:
 print('p cnf',N,len(L)+len(X),file=file)
 for z in L:print(*z,0,file=file)
 for z in X:print('x'+str(z[0]),*z[1:],0,file=file)
cmd=['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(a.seconds),'--random',str(a.seed),'--verb','0','--sampling',','.join(map(str,range(1,N1+1))),'--onlysampling','--maxsol','1',str(f.with_suffix('.xcnf'))]
try:
 zz=subprocess.run(cmd,capture_output=True,text=True,timeout=a.seconds+10);text=zz.stdout+zz.stderr
except subprocess.TimeoutExpired as e0:text=(e0.stdout or b'').decode()+'\nTIMEOUT\n'
with f.with_suffix('.log').open('x')as file:file.write(text)
model=[];out=[];status='incomplete'
for line in text.splitlines():
 if line in ('s UNSATISFIABLE','s SATISFIABLE','s UNKNOWN'):status=line[2:].lower()
 if not line.startswith('v '):continue
 model.extend(map(int,line.split()[1:]))
 if len(model)!=N1+1 or model[-1]:continue
 P=set(x for x in model if x>0);model=[]
 X0,Y0=[[mask(i for i,j in enumerate(W)if j in P)for W in Z]for Z in [A,B]]
 Z0=[mask(i for i,j in enumerate(W)if j in P)for W in Z1]
 C0=[mask(j for j in range(2)if C[j][h]in P)for h in range(n)]
 assert all(xsum(R[h]for h in range(n)if C0[h]>>j&1)==xsum(pair(x,y)for x,y,z in zip(X0,Y0,Z0)if z>>j&1)for j in range(2))
 for Q in opts:
  h=Q['helpers'];P0=Q['patterns'];D0=C0.copy();T=T0.copy();zv=Q['zv']
  for i,t,m in Q['altered']:
   T[i]=tuple(t);D0[i]=xsum(C0[j]for j in bits(int(m)))
  if tuple(D0[p]for p in h)!=tuple(P0):continue
  terms=[]
  for g,V in enumerate(T):
   if g in h:continue
   v=list(V);v[a.axis]^=zv[D0[g]]
   if all(v):terms.append(v)
  for X1,Y1,J in zip(X0,Y0,Z0):
   t=[0]*3;t[k]=X1;t[l]=Y1;t[a.axis]=zv[J]
   if all(t):terms.append(t)
  truth={(7*i+k0,9*k0+j,7*j+i)for i,k0,j in itertools.product(range(7),range(7),range(9))}
  W=set()
  for t in terms:W.symmetric_difference_update(itertools.product(*[list(bits(w))for w in t]))
  assert W==truth and len(terms)<=312
  T0out=dict(n=O['n'],m=len(terms))
  for i,s in enumerate('uvw'):T0out[s]=[[int(v[i]>>j&1)for j in range(len(O[s][0]))]for v in terms]
  with open(stem+f'-F2-exact{len(terms)}-{len(out)}.json','x')as file:json.dump(T0out,file,separators=(',',':'));file.write('\n')
  out.append(dict(trace=Q['trace'],helpers=h,paid_rank=len(terms)))
 assert out
print(a.axis,'genuine raw basis exchange pencils',len(opts),status,out,flush=True)
with f.with_suffix('.json').open('x')as file:json.dump(dict(status=status,axis=a.axis,families=len(opts),options=opts,solutions=out),file,indent=2);file.write('\n')
