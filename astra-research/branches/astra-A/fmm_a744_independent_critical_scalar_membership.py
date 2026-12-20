"""Independent reduced membership + canonical rank-two basis for critical scalar screens."""
import argparse,collections,itertools,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--seconds',type=int,default=80);p.add_argument('--seed',type=int,default=9);p.add_argument('--maxsol',type=int,default=300)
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
Q={}
for i,x in reversed(list(enumerate(D))):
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
P=sorted(R);Non={i for i in range(d*e)if i not in R};DU=collections.defaultdict(list);CU=collections.defaultdict(list)
for j,(x,c) in R.items():
 for k in bits(x^(1<<j)):DU[k].append(j)
 for k in bits(c):CU[k].append(j)
def qu(x):
 c=0
 for j,(y,b) in R.items():
  if x>>j&1:x^=y;c^=b
 return x,c
G=collections.defaultdict(list);Z='uvw'[a.axis];hz=[bt(v)for v in O[Z]]
for i,v in enumerate(hz):G[v].append(i)
planes=set(tuple(sorted((u,v,u^v)))for u,v in itertools.combinations(G,2))
opts=[]
for x,y,z in planes:
 h=sorted(G.get(x,[])+G.get(y,[])+G.get(z,[]))
 if len(h)<4:continue
 tr={x:1,y:2,z:3}
 for U in itertools.combinations(h,4):
  s=tuple(tr[hz[j]]for j in U)
  if len(set(s))<2:continue
  for t in (1,2,3):
   P0=tuple((u&t).bit_count()%2 for u in s)
   if sum(P0)<3:continue
   ix=[j for j,p in zip(U,P0)if p]
   if len(ix)==3 and len(set(hz[j]for j in ix))==1:continue
   opts.append((U,P0))
N=0;L=[];X=[]
def fresh():
 global N
 N+=1;return N
def AND(x,y):
 z=fresh();L.extend([[-z,x],[-z,y],[z,-x,-y]]);return z
def OR(x,y):
 z=fresh();L.extend([[z,-x],[z,-y],[-z,x,y]]);return z
def parity(v):
 z=fresh();X.append([-z,*v]);return z
U=[[fresh()for _ in range(d)]for _ in range(2)];V=[[fresh()for _ in range(e)]for _ in range(2)];N0=N
for w in U+V:L.append(w)
L.append([parity(z)for z in zip(*V)])
p1=fresh();p2=fresh();L.extend([[-p1],[-p2]])
for x,y in zip(*U):
 L.extend([[-y,p2,p1],[-y,p2,-x]])
 p1=OR(p1,x);p2=OR(p2,y)
XY=[[AND(U[q][i],V[q][j])for i,j in itertools.product(range(d),range(e))]for q in range(2)]
M={j:parity([XY[0][j],XY[1][j]])for j in P}
for j in sorted(Non):X.append([-XY[0][j],XY[1][j],*[M[i]for i in DU[j]]])
C=[parity([M[j]for j in CU[k]])for k in range(n)]
H0=[]
for h,p0 in sorted(opts):
 z=fresh();H0.append(z)
 for i,b in zip(h,p0):L.append([-z,C[i] if b else -C[i]])
L.append(H0)
known=json.load(open(f'FMM-A738-critical-scalar-matrix-enumeration-critical-high-free{a.axis}-r2-seed2.json'));Known=set()
for U0 in known['solutions']:
 c=mask(i for i,x in enumerate(U0['frozen_anchor_update_patterns'])if x);T=xsum(D[i]for i in bits(c));u,v=qu(T);assert not u and c==v;Known.add(T)
 L.append([-M[j]if T>>j&1 else M[j]for j in P])
f=Path(f'FMM-A744-independent-critical-scalar-axis{a.axis}-seed{a.seed}')
with f.with_suffix('.xcnf').open('x')as file:
 print('p cnf',N,len(L)+len(X),file=file)
 for z in L:print(*z,0,file=file)
 for z in X:print('x'+str(z[0]),*z[1:],0,file=file)
cmd=['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(a.seconds),'--random',str(a.seed),'--verb','0','--sampling',','.join(map(str,M.values())),'--onlysampling','--maxsol',str(a.maxsol),str(f.with_suffix('.xcnf'))]
try:
 zz=subprocess.run(cmd,capture_output=True,text=True,timeout=a.seconds+10);text=zz.stdout+zz.stderr
except subprocess.TimeoutExpired as e0:text=(e0.stdout or b'').decode()+'\nTIMEOUT\n'
with f.with_suffix('.log').open('x')as file:file.write(text)
model=[];out=[];status='incomplete'
for line in text.splitlines():
 if line in ('s UNSATISFIABLE','s SATISFIABLE','s UNKNOWN'):status=line[2:].lower()
 if not line.startswith('v '):continue
 model.extend(map(int,line.split()[1:]))
 if len(model)!=len(M)+1 or model[-1]:continue
 P0=set(v for v in model if v>0);model=[]
 raw=xsum(R[j][0]for j in P if M[j]in P0);assert raw not in Known;Known.add(raw)
 assert qu(raw)[0]==0;c=qu(raw)[1];assert raw==xsum(D[i]for i in bits(c))
 H=[(U,F)for U,F in opts if tuple(c>>i&1 for i in U)==F];assert H
 rows=[(raw>>(i*e))&((1<<e)-1)for i in range(d)];u=next(t for t in rows if t);v=next(t for t in rows if t and t!=u);w=u^v;assert set(rows)<={0,u,v,w}
 X0=[mask(i for i,t in enumerate(rows)if t in (u,w)),mask(i for i,t in enumerate(rows)if t in (v,w))]
 out.append(dict(first=[list(bits(x))for x in X0],second=[list(bits(u)),list(bits(v))],frozen_anchor_update_patterns=[c>>i&1 for i in range(n)],
  affected=list(H[0][0]),required_coefficients=list(H[0][1]),all_affected=[list(h)for h,F in H],all_required=[list(F)for h,F in H]))
print(a.axis,'patterns',len(opts),'excluded previously found matrices',len(known['solutions']),status,'new',len(out),flush=True)
with f.with_suffix('.json').open('x')as file:json.dump(dict(status=status,axis=a.axis,patterns=len(opts),blocked_old=len(known['solutions']),solutions=out),file,indent=2);file.write('\n')
