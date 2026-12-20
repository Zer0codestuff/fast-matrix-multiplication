"""Find rank-two outside slices supported on dependent helpers whose physical factors survive every known separator."""
import argparse,collections,itertools,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('block',type=int);p.add_argument('axis',type=int)
p.add_argument('--seconds',type=int,default=80);p.add_argument('--maxsol',type=int,default=48);p.add_argument('--seed',type=int,default=2)
a=p.parse_args()
Q=json.load(open('FMM-A467-local-mm-core-physical-gauge-orbits.json'));O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
G=next(V for V in json.load(open('FMM-A720-dependency-prerequisite-for-unrestricted-thaw.json'))if [V['block'],V['axis']]==[a.block,a.axis])
S=next(V for V in json.load(open('FMM-A716-one-anchor-cover-independent.json'))if [V['block'],V['axis']]==[a.block,a.axis])
assert S['cover_all_one_edits']
I=[i for i in range(313)if i not in Q['cores'][a.block]['slots']]
k,l=[i for i in range(3)if i!=a.axis];u,v='uvw'[k],'uvw'[l];d,e=[len(O[p][0])for p in (u,v)]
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
N=0;L=[];X=[]
def fresh():
 global N
 N+=1;return N
def AND(x,y):
 z=fresh();L.extend([[-z,x],[-z,y],[z,-x,-y]]);return z
def parity(V):
 z=fresh();X.append([-z,*V]);return z
U=[[fresh()for _ in range(d)]for _ in range(2)];V=[[fresh()for _ in range(e)]for _ in range(2)];O0=N
for w in U+V:L.append(w)
L.append([parity(z)for z in zip(*V)])
pref=fresh();L.append([pref]);cand=[]
for i,j in zip(U[0][::-1],U[1][::-1]):
 cand.append(AND(pref,AND(-i,j)));pref=AND(pref,-parity([i,j]))
L.append(cand)
C={j:fresh()for j in I};E=collections.defaultdict(list);R={}
for h in I:
 x,y=bt(O[u][h]),bt(O[v][h]);R[h]=pair(x,y)
 for i,j in itertools.product(bits(x),bits(y)):E[i,j].append(C[h])
for i,j in itertools.product(range(d),range(e)):
 x=AND(U[0][i],V[0][j]);y=AND(U[1][i],V[1][j]);X.append([-x,y,*E[i,j]])
for F in S['retractions']:
 for W,W0 in zip([U,V],F['physical_matrices']):
  n=max(W0).bit_length()
  for w in W:
   L.append([parity([p for p,x in zip(w,W0)if x>>i&1])for i in range(n)])
B=[]
for h,j in G['dependent_pairs']:
 w=fresh();B.append(w);L.extend([[-w,C[h]],[-w,C[j]]])
L.append(B)
f=Path(f'FMM-A722-safe-two-outside-block{a.block}-axis{a.axis}-seed{a.seed}')
with f.with_suffix('.xcnf').open('x')as file:
 print('p cnf',N,len(L)+len(X),file=file)
 for z in L:print(*z,0,file=file)
 for z in X:print('x'+str(z[0]),*z[1:],0,file=file)
cmd=['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(a.seconds),'--random',str(a.seed),'--verb','0','--sampling',','.join(map(str,range(1,O0+len(I)+1))),'--onlysampling','--maxsol',str(a.maxsol),str(f.with_suffix('.xcnf'))]
try:
 z=subprocess.run(cmd,capture_output=True,text=True,timeout=a.seconds+10);text=z.stdout+z.stderr
except subprocess.TimeoutExpired as e:text=(e.stdout or b'').decode()+'\nTIMEOUT\n'
with f.with_suffix('.log').open('x')as file:file.write(text)
model=[];out=[];status='incomplete'
for l in text.splitlines():
 if l in ('s UNSATISFIABLE','s SATISFIABLE','s UNKNOWN'):status=l[2:].lower()
 if not l.startswith('v '):continue
 model.extend(map(int,l.split()[1:]))
 if len(model)!=O0+len(I)+1 or model[-1]:continue
 B0=set(x for x in model if x>0);model=[]
 X0,Y0=[[mask(i for i,j in enumerate(W)if j in B0)for W in Z]for Z in [U,V]]
 assert all(X0+Y0)and X0[0]!=X0[1]and Y0[0]!=Y0[1]
 H=[i for i,v in C.items()if v in B0];P0=[G for G in G['dependent_pairs']if all(j in H for j in G)]
 assert P0 and xsum(R[i]for i in H)==(pair(X0[0],Y0[0])^pair(X0[1],Y0[1]))
 for R0 in S['retractions']:
  for X1,V1 in zip([X0,Y0],R0['physical_matrices']):
   assert all(xsum(V1[j]for j in bits(x))for x in X1)
 out.append(dict(first=list(map(lf:=lambda x:list(bits(x)),X0)),second=list(map(lf,Y0)),anchor_support=H,helper_pairs=P0))
print(a.block,a.axis,status,'compatible safe factorizations',len(out),'weights',[len(z['anchor_support'])for z in out],flush=True)
with f.with_suffix('.json').open('x')as file:json.dump(dict(status=status,block=a.block,axis=a.axis,solutions=out),file,indent=2);file.write('\n')
