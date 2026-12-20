"""Existence of a separable native retraction that kills all fixed paired anchor dyads."""
import json,itertools,subprocess,argparse,collections
from pathlib import Path
from fractions import Fraction
p=argparse.ArgumentParser();p.add_argument('block',type=int);p.add_argument('axis',type=int)
p.add_argument('--seconds',type=int,default=30);p.add_argument('--seed',type=int,default=2);p.add_argument('--slack',type=int,default=0);a=p.parse_args()
A=json.load(open('FMM-A506-odd-denominator-four-core-alignment.json'));O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));Q=json.load(open(A['source']))
P=[[[int(Fraction(x))for x in q]for q in row]for row in A['global_lift']]
b=a.block;U=P[0][6*b:6*b+6]; W=P[2][6*b:6*b+6]
V=P[1][9*b:9*b+9]if b<3 else [[sum(P[1][9*i+j][k]for i in range(3))for k in range(63)]for j in range(9)]
T=(W,V,U);D=[49,63,63]
def mask(X):return sum(1<<j for j,x in enumerate(X)if x%2)
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def basis(V):
 H={}
 for i,x in enumerate(V):
  c=1<<i
  while x:
   k=x.bit_length()-1
   if k not in H:H[k]=(x,c);break
   v,z=H[k];x^=v;c^=z
  assert x
 return H
def quot(x,H):
 c=0
 for k,(v,w) in sorted(H.items(),reverse=True):
  if x>>k&1:x^=v;c^=w
 return x,c
N=0;L=[];X=[]
def fresh():
 global N
 N+=1;return N
I=[j for j in range(313)if j not in Q['cores'][a.block]['slots']]
keys=[i for i in range(3)if i!=a.axis]
J=[];F=[]
for j in keys:
 f=basis(list(map(mask,T[j])));d0=len(T[j]);E=[i for i in range(D[j])if i not in f];assert len(E)+d0==D[j]
 free={i:[fresh()for _ in range(d0)]for i in E};J.append(free);F.append(f)
weights=N;K=[];SK=[]
def suppress(q,v,k,nd):
 z=fresh()
 for i in range(nd):
  t=fresh();X.append([(-t if not (v>>i&1)else t),*[k[b][i]for b in bits(q)]]);L.append([-z,-t])
 return z
for j in I:
 U0=[]
 for u,k,f in zip(keys,J,F):
  x=mask(O['uvw'[u]][j]);q,v=quot(x,f);U0.append(suppress(q,v,k,len(T[u])))
 if a.slack:
  w=fresh();SK.append(w);U0.append(w)
 L.append(U0)
if a.slack:
 C={}
 for i,x in enumerate(SK,1):
  for j in range(1,min(i,a.slack+1)+1):
   z=fresh();C[i,j]=z;p0=C.get((i-1,j));p1=C.get((i-1,j-1))
   L.append([-p0,z]if p0 else [z,-z])
   L.append([-x,-p1,z]if p1 else ([-x,z]if j==1 else [z,-z]))
 L.append([-C[len(SK),a.slack+1]])
f=Path(f'FMM-A710-global-separable-retraction-block{a.block}-axis{a.axis}-slack{a.slack}-seed{a.seed}')
with f.with_suffix('.xcnf').open('x')as file:
 print('p cnf',N,len(L)+len(X),file=file)
 for z in L:print(*z,0,file=file)
 for z in X:print('x'+str(z[0]),*z[1:],0,file=file)
cmd=['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(a.seconds),'--random',str(a.seed),'--verb','0','--sampling',','.join(map(str,range(1,weights+1))),'--onlysampling',str(f.with_suffix('.xcnf'))]
try:
 z=subprocess.run(cmd,capture_output=True,text=True,timeout=a.seconds+10);text=z.stdout+z.stderr
except subprocess.TimeoutExpired as e:text=(e.stdout or b'').decode()+'\nTIMEOUT\n'
with f.with_suffix('.log').open('x')as q:q.write(text)
model=[];status='incomplete'
for l in text.splitlines():
 if l in ('s UNSATISFIABLE','s SATISFIABLE','s UNKNOWN'):status=l[2:].lower()
 if l.startswith('v '):model+=list(map(int,l.split()[1:]))
out=None
if status=='satisfiable':
 assert len(model)==weights+1 and model[-1]==0
 B=set(x for x in model if x>0)
 def image(x,w,f):q,v=quot(x,f);return v^xsum(mask([j in B for j in w[i]])for i in bits(q))
 def xsum(V):
  z=0
  for x in V:z^=x
  return z
 R0=[{j:image(mask(O['uvw'[k]][j]),w,f)for j in I}for k,w,f in zip(keys,J,F)]
 kill=[[j for j,u in V.items()if u==0]for V in R0]
 missing=[j for j in I if all(V[j]for V in R0)];assert len(missing)<=a.slack
 out=dict(kill_indices=kill,missing=missing,retractions=[{i:[x in B for x in D]for i,D in w.items()}for w in J])
print(a.block,a.axis,a.slack,status,None if out is None else list(map(len,out['kill_indices'])),flush=True)
with f.with_suffix('.json').open('x')as q:json.dump(dict(status=status,block=a.block,axis=a.axis,allowed_slack=a.slack,witness=out),q,indent=2);q.write('\n')
