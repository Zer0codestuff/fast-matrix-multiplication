"""Third free direction may resolve a closed four-helper pencil: targeted exact five-to-four construction."""
import argparse,collections,itertools,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('source');p.add_argument('--index',type=int,default=0);p.add_argument('--seconds',type=int,default=95);p.add_argument('--seed',type=int,default=2)
a=p.parse_args()
F=json.load(open(a.source));S=F['solutions'][a.index];ax=F['axis'];H=S['affected'];pat=S['required_coefficients'];c1=S['frozen_anchor_update_patterns']
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));s,t=[i for i in range(3)if i!=ax];u,v='uvw'[s],'uvw'[t];d,e=len(O[u][0]),len(O[v][0]);n=313;r=4
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def pair(u,v):return sum(v<<(i*e)for i in bits(u))
def xsum(G):
 x=0
 for u in G:x^=u
 return x
T0=list(zip(*(list(map(bt,O[p]))for p in 'uvw')))
R=[pair(v[s],v[t])for v in T0];M1=xsum(R[h]for h in range(n)if c1[h]);assert M1==xsum(pair(mask(x),mask(y))for x,y in zip(S['first'],S['second']))
zh=[T0[i][ax]for i in H];T=sorted(set(zh)|{x^y for x,y in itertools.combinations(zh,2)}-{0});T=list(set(T)-{0});assert len(T)==3
codes=[(x,y,[(int(q in (x,x^y)),int(q in (y,x^y)))for q in zh])for x,y in itertools.permutations(sorted(T),2)]
g=[(x,y,[b for aa,b in V])for x,y,V in codes if tuple(aa for aa,b in V)==tuple(pat)];assert len(g)==2
z1,z2,pat2=g[0]
options=[i for i,t0 in enumerate(T0)if t0[ax]not in T and i not in H and not c1[i]]
L=[];X=[];N=0;AB={}
def fresh():
 global N
 N+=1;return N
def AND(x,y):
 p=tuple(sorted([x,y]))
 if p[0]==p[1]:return p[0]
 if p in AB:return AB[p]
 z=fresh();L.extend([[-z,x],[-z,y],[z,-x,-y]]);AB[p]=z;return z
def parity(V):
 z=fresh();X.append([-z,*V]);return z
A=[[fresh()for _ in range(d)]for _ in range(r)];B=[[fresh()for _ in range(e)]for _ in range(r)]
Z1=[[fresh(),fresh(),fresh()]for _ in range(r)];N0=N
C=[[fresh()for _ in range(n)]for j in range(2)]
N1=N;E=collections.defaultdict(list);S0=[]
for h in range(n):
 t0=T0[h]
 for i,j in itertools.product(bits(t0[s]),bits(t0[t])):E[i,j].append(h)
for i,b in zip(H,pat2):
 L.append([C[0][i]if b else -C[0][i]]);L.append([-C[1][i]])
for h in options:
 z=fresh();S0.append(z);L.extend([[-z,-C[0][h]],[-z,C[1][h]]])
L.append(S0)
# If just one paid product carries the new exterior free direction, eliminate it by projecting
# out that direction. The newly added helper is re-frozen with an arbitrary free-vector change,
# contradicting the already excluded four-helper pencil. This necessary clause is exact.
L.append([AND(Z1[i][2],Z1[j][2])for i,j in itertools.combinations(range(r),2)])
for i,j in itertools.product(range(d),range(e)):
 W=[AND(A[t][i],B[t][j])for t in range(r)]
 V=[AND(w,Z1[t][0])for t,w in enumerate(W)]
 X.append([(1 if M1>>(i*e+j)&1 else -1)*V[0],*V[1:]])
 for k0 in range(2):
  P=[AND(w,Z1[t][k0+1])for t,w in enumerate(W)]+[C[k0][h]for h in E[i,j]]
  X.append([-P[0],*P[1:]])
for i in range(1,r):
 P=fresh();L.append([P]);BB=[]
 for x,y in zip(A[i-1][::-1],A[i][::-1]):
  BB.append(AND(P,AND(-x,y)));P=AND(P,-parity([x,y]))
 L.append(BB+[P])
stem=f'FMM-A753-five-to-four-free{ax}-H{"-".join(map(str,H))}-matrix{a.index}-seed{a.seed}';f=Path(stem)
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
 C0=[c1]+[[int(j in P)for j in V]for V in C]
 assert all(xsum(R[h]for h in range(n)if C0[j][h])==xsum(pair(x,y)for x,y,z in zip(X0,Y0,Z0)if z>>j&1)for j in range(3))
 for h in options:
  if C0[1][h] or not C0[2][h]:continue
  z3=T0[h][ax];U0=set(H+[h])
  terms=[]
  for j,V in enumerate(T0):
   if j in U0:continue
   v=list(V);v[ax]^=xsum(z for i,z in enumerate([z1,z2,z3])if C0[i][j])
   if all(v):terms.append(v)
  for X1,Y1,J in zip(X0,Y0,Z0):
   t0=[0]*3;t0[s]=X1;t0[t]=Y1;t0[ax]=xsum(z for i,z in enumerate([z1,z2,z3])if J>>i&1)
   if all(t0):terms.append(t0)
  truth={(7*i+k0,9*k0+j,7*j+i)for i,k0,j in itertools.product(range(7),range(7),range(9))}
  W=set()
  for t0 in terms:W.symmetric_difference_update(itertools.product(*[list(bits(w))for w in t0]))
  assert W==truth and len(terms)<=312
  T0out=dict(n=O['n'],m=len(terms))
  for i,s0 in enumerate('uvw'):T0out[s0]=[[int(v[i]>>j&1)for j in range(len(O[s0][0]))]for v in terms]
  with open(stem+f'-F2-exact{len(terms)}-{len(out)}.json','x')as file:json.dump(T0out,file,separators=(',',':'));file.write('\n')
  out.append(dict(helpers=sorted(U0),paid_rank=len(terms)))
 assert out
print(ax,H,'fifth candidates',len(options),status,out,flush=True)
with f.with_suffix('.json').open('x')as file:json.dump(dict(status=status,axis=ax,base_helpers=H,options=options,solutions=out),file,indent=2);file.write('\n')
