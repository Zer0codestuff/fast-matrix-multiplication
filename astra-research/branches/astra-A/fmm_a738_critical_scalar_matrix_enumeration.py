"""Simultaneous two-slice affine pencil test for every literal rank-two four-helper family."""
import argparse,collections,itertools,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--paid',type=int,default=3);p.add_argument('--replay',action='store_true');p.add_argument('--mode',choices=['full-four','triple-slice','critical-high'],default='full-four')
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
# One selected scalar slice. For full-four, helper free planes have only two occupied lines;
# for triple-slice, no constituent slice can be rank one, hence all three must have rank at most two.
if a.mode=='full-four':
 opts=[(h,(1,1,1,1))for h,s,x,y in opts if len(set(s))==2]
elif a.mode=='critical-high':
 L0=[]
 for h,s,x,y in opts:
  for t in (1,2,3):
   P=tuple((u&t).bit_count()%2 for u in s)
   if sum(P)<3:continue
   ix=[j for j,p in zip(h,P)if p]
   if len(ix)==3 and len(set(hz[j]for j in ix))==1:continue # A730 isolated the full literal group.
   L0.append((h,P))
 opts=L0
else:
 W=json.load(open(f'FMM-A735-full-physical-raw-rankone-axis{a.axis}-min1-seed2.json'));assert W['status']=='unsatisfiable'
 Raw=[mask(t['anchors'])for t in W['verified_solutions']]
 L0=[]
 for h,s,x,y in opts:
  if len(set(s))!=3:continue
  hm=mask(h);P=[mask(i for i,v in zip(h,s)if (t&v).bit_count()%2)for t in (1,2,3)]
  if any(any(M&hm==w for M in Raw)for w in P):continue
  v=next(v for v in P if v.bit_count()==3)
  L0.append((h,tuple(v>>j&1 for j in h)))
 opts=L0
def fresh():
 global N
 N+=1;return N
def AND(x,y):
 z=fresh();L.extend([[-z,x],[-z,y],[z,-x,-y]]);return z
def parity(V):
 z=fresh();X.append([-z,*V]);return z
n=len(O[u]);assert n==313;ni=1
U=[[fresh()for _ in range(d)]for _ in range(r)];V=[[fresh()for _ in range(e)]for _ in range(r)]
A=[[fresh()for _ in range(ni)]for _ in range(r)];N0=N
C=[[fresh()for _ in range(n)]for j in range(ni)];J=[];E=collections.defaultdict(list);R=[]
for U0,S in opts:
 w=fresh();J.append(w)
 for h,b in zip(U0,S):
  for j in range(ni):L.append([-w,C[j][h]if b>>j&1 else -C[j][h]])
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
stem=f'FMM-A738-critical-scalar-matrix-enumeration-{a.mode}-free{a.axis}-r{r}-seed{a.seed}';f=Path(stem)
if a.replay:
 text=f.with_suffix('.log').read_text()
else:
 with f.with_suffix('.xcnf').open('x')as file:
  print('p cnf',N,len(L)+len(X),file=file)
  for z in L:print(*z,0,file=file)
  for z in X:print('x'+str(z[0]),*z[1:],0,file=file)
 cmd=['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(a.seconds),'--random',str(a.seed),'--verb','0','--sampling',','.join(map(str,C[0])),'--onlysampling','--maxsol',str(a.maxsol),str(f.with_suffix('.xcnf'))]
 try:
  zz=subprocess.run(cmd,capture_output=True,text=True,timeout=a.seconds+10);text=zz.stdout+zz.stderr
 except subprocess.TimeoutExpired as e0:text=(e0.stdout or b'').decode()+'\nTIMEOUT\n'
 with f.with_suffix('.log').open('x')as file:file.write(text)
model=[];out=[];status='incomplete'
for line in text.splitlines():
 if line in ('s UNSATISFIABLE','s SATISFIABLE','s UNKNOWN'):status=line[2:].lower()
 if not line.startswith('v '):continue
 model.extend(map(int,line.split()[1:]))
 if len(model)!=n+1 or model[-1]:continue
 B0=set(x for x in model if x>0);model=[]
 H=[int(C[0][j]in B0)for j in range(n)]
 roots=[(U0,S)for U0,S in opts if tuple(H[j]for j in U0)==S]
 assert roots
 raw=xsum(R[h]for h in range(n)if H[h])
 rows=[(raw>>(i*e))&((1<<e)-1)for i in range(d)]
 u0=next(z for z in rows if z);u1=next((z for z in rows if z and z!=u0),0)
 if u1:
  w=u0^u1;assert set(rows)<={0,u0,u1,w}
  X0=[mask(i for i,z in enumerate(rows)if z in {u0,w}),mask(i for i,z in enumerate(rows)if z in {u1,w})];Y0=[u0,u1]
 else:X0=[mask(i for i,z in enumerate(rows)if z)];Y0=[u0]
 assert raw==xsum(pair(x,y)for x,y in zip(X0,Y0))
 out.append(dict(first=[list(bits(x))for x in X0],second=[list(bits(x))for x in Y0],
  frozen_anchor_update_patterns=H,affected=list(roots[0][0]),required_coefficients=list(roots[0][1]),all_affected=[list(T0)for T0,S in roots],all_required=[list(S)for T0,S in roots]))
print(a.axis,'target families',len(opts),'tested paid',r,status,'solutions',len(out),'matched families',[q['affected']for q in out][:8],flush=True)
with f.with_suffix('.json').open('x')as file:json.dump(dict(status=status,axis=a.axis,families=len(opts),paid=r,solutions=out),file,indent=2);file.write('\n')
