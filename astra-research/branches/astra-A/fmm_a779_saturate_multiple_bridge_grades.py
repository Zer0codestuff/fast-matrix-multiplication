"""One exact rank-one census in S plus the entire span of the critical exterior grades."""
import argparse,collections,itertools,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--candidates',type=int,nargs='+',default=[0,1]);p.add_argument('--seconds',type=int,default=80);p.add_argument('--maxsol',type=int,default=1000);p.add_argument('--seed',type=int,default=2)
a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));s,t=['uvw'[i]for i in range(3)if i!=a.axis]
d,e=len(O[s][0]),len(O[t][0]);n=313
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def pair(u,v):return sum(v<<(i*e)for i in bits(u))
def xsum(G):
 x=0
 for u in G:x^=u
 return x
D=[pair(bt(x),bt(y))for x,y in zip(O[s],O[t])]
F=json.load(open(f'FMM-A759-critical-coset-axis{a.axis}.json'))
OLD=json.load(open(f'FMM-A765-full-critical-grade-span-axis{a.axis}-seed2.json'));assert OLD['status']=='unsatisfiable'
C0=json.load(open(f'FMM-A768-extra-grade-bridge-axis{a.axis}.json'))['candidates']
sel='-'.join(map(str,a.candidates))
H=[int(x,16)for x in OLD['grade_basis']]+[int(C0[c]['new_grade'],16)for c in a.candidates]
Q={}
for i,x in reversed(list(enumerate(D+H))):
 c=1<<i
 while x:
  k=(x&-x).bit_length()-1
  if k not in Q:Q[k]=(x,c);break
  y,b=Q[k];x^=y;c^=b
 assert x
R={}
for j,(x,c) in sorted(Q.items(),reverse=True):
 for u,(y,v) in R.items():
  if x>>u&1:x^=y;c^=v
 R[j]=(x,c)
P=sorted(R);Non={i for i in range(d*e)if i not in R};DU=collections.defaultdict(list)
for j,(x,c) in R.items():
 for k in bits(x^(1<<j)):DU[k].append(j)
def qu(x):
 c=0
 for j,(y,b) in R.items():
  if x>>j&1:x^=y;c^=b
 return x,c
A0={}
from pathlib import Path
G=[OLD]
for j in a.candidates:
 path=Path(f'FMM-A770-extended-grade-span-axis{a.axis}-candidate{j}-seed2.json')
 if path.exists():G.append(json.load(path.open()))
for D0 in G:
 for x,y,c0 in D0['known_atoms']+D0['new_atoms']:
  u,v=map(int,(x,y));r,c=qu(pair(u,v));assert not r and c&((1<<n)-1)==int(c0)&((1<<n)-1)
  A0[u,v]=c
L=[];X=[];N=d+e;B={}
def fresh():
 global N
 N+=1;return N
for i,j in itertools.product(range(d),range(e)):
 x=i+1;y=d+j+1;k=i*e+j
 if k in Non and k not in DU:L.append([-x,-y]);continue
 z=fresh();B[k]=z;L.extend([[-z,x],[-z,y],[z,-x,-y]])
for j,Js in sorted(DU.items()):X.append([-B[j],*[B[k]for k in Js]])
L.extend([list(range(1,1+d)),list(range(1+d,1+d+e))])
for u,v in A0:L.append([-(i+1)if u>>i&1 else i+1 for i in range(d)]+[-(d+i+1)if v>>i&1 else d+i+1 for i in range(e)])
f=Path(f'FMM-A779-multiple-grade-span-axis{a.axis}-candidates{sel}-seed{a.seed}')
print(a.axis,'grade basis',len(H),'known blocked',len(A0),'variables',N,'clauses',len(L)+len(X),flush=True)
with f.with_suffix('.xcnf').open('x')as file:
 print('p cnf',N,len(L)+len(X),file=file)
 for z in L:print(*z,0,file=file)
 for z in X:print('x'+str(z[0]),*z[1:],0,file=file)
cmd=['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(a.seconds),'--random',str(a.seed),'--verb','0','--sampling',','.join(map(str,range(1,d+e+1))),'--onlysampling','--maxsol',str(a.maxsol),str(f.with_suffix('.xcnf'))]
try:
 zz=subprocess.run(cmd,capture_output=True,text=True,timeout=a.seconds+10);text=zz.stdout+zz.stderr
except subprocess.TimeoutExpired as e0:text=(e0.stdout or b'').decode()+'\nTIMEOUT\n'
with f.with_suffix('.log').open('x')as file:file.write(text)
model=[];out=[];status='incomplete';seen=set(A0)
for line in text.splitlines():
 if line in ('s UNSATISFIABLE','s SATISFIABLE','s UNKNOWN'):status=line[2:].lower()
 if not line.startswith('v '):continue
 model.extend(map(int,line.split()[1:]))
 if len(model)!=d+e+1 or model[-1]:continue
 P0=set(v for v in model if v>0);model=[]
 u=mask(i for i in range(d)if i+1 in P0);v=mask(i for i in range(e)if d+i+1 in P0);assert u and v and (u,v)not in seen
 seen.add((u,v));w,c=qu(pair(u,v));assert not w and c>>n
 assert pair(u,v)==xsum((D+H)[i]for i in bits(c))
 out.append([str(u),str(v),str(c)])
stats=collections.Counter(int(q[2])>>n for q in out)
print(a.axis,'grades',len(H),'known',len(A0),status,'new atoms',len(out),'new populated grades',len(stats),flush=True)
with f.with_suffix('.json').open('x')as file:json.dump(dict(status=status,axis=a.axis,grade_basis=list(map(hex,H)),known_atoms=[[str(x),str(y),str(c)]for (x,y),c in A0.items()],
 new_atoms=out,new_atom_count_by_grade=stats),file,separators=(',',':'));file.write('\n')
