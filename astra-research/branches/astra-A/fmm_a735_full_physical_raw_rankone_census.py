"""Find meaningful double-exterior quotient dyads by exact XOR-AND membership."""
import itertools,collections,json,argparse,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('block',type=int);p.add_argument('axis',type=int);p.add_argument('--weight',type=int,default=9)
p.add_argument('--seconds',type=int,default=75);p.add_argument('--maxsol',type=int,default=12);p.add_argument('--seed',type=int,default=1)
a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
s,t=['uvw'[i]for i in range(3)if i!=a.axis]
T=[(i,[j for j,x in enumerate(u)if x%2],[j for j,x in enumerate(v)if x%2])for i,(u,v)in enumerate(zip(O[s],O[t]))]
m=len(T)
coords=[sorted(set(itertools.chain.from_iterable(t[i]for t in T)))for i in [1,2]]
A={j:i+1 for i,j in enumerate(coords[0])};B={j:i+1+len(A)for i,j in enumerate(coords[1])}
ofs=len(A)+len(B);N=ofs+m;L=[];X=[]
def fresh():
 global N
 N+=1;return N
S=collections.defaultdict(list)
for h,(i,u,v) in enumerate(T):
 for j,k in itertools.product(u,v):S[j,k].append(ofs+1+h)
for j,k in itertools.product(A,B):
 x,y=A[j],B[k];C=S.get((j,k))
 if not C:L.append((-x,-y));continue
 if len(C)==1:z=C[0]
 else:z=fresh();X.append([z,*C])
 L.extend([(-z,x),(-z,y),(z,-x,-y)])
L.extend([tuple(A.values()),tuple(B.values())])
# Sequential lower bound: p[i,j] true forces existence of at least j true c's in the prefix.
C={}
for i in range(1,m+1):
 for j in range(1,min(i,a.weight)+1):
  z=fresh();C[i,j]=z
  p0=C.get((i-1,j));p1=C.get((i-1,j-1));x=ofs+i
  L.append((-z,p0,x)if p0 else (-z,x))
  if j>1:
   assert p1
   L.append((-z,p0,p1)if p0 else(-z,p1))
L.append([C[m,a.weight]])
base=Path(f'FMM-A735-full-physical-raw-rankone-axis{a.axis}-min{a.weight}-seed{a.seed}')
with base.with_suffix('.xcnf').open('x')as f:
 print(f'p cnf {N} {len(L)+len(X)}',file=f)
 for row in L:print(*row,0,file=f)
 for row in X:print('x'+str(-row[0]),*row[1:],0,file=f)
exe='../astra-F/sat-local/cms/build/cryptominisat5'
cmd=[exe,'--maxtime',str(a.seconds),'--random',str(a.seed),'--verb','0','--sampling',','.join(map(str,range(1,ofs+m+1))),'--onlysampling','--maxsol',str(a.maxsol),str(base.with_suffix('.xcnf'))]
try:
 R=subprocess.run(cmd,capture_output=True,text=True,timeout=a.seconds+10);text=R.stdout+R.stderr
except subprocess.TimeoutExpired as e:text=(e.stdout or b'').decode()+'\nTIMEOUT\n'
with base.with_suffix('.log').open('x')as f:f.write(text)
def put(u,R):
 while u:
  j=u.bit_length()-1
  if j not in R:R[j]=u;return
  u^=R[j]
def matroid_union(S):
 # Explicit feasibility by ordinary augmenting paths for two graphic-style linear matroids.
 U=[sum(1<<j for j in v)for h in S for v in [T[h][1]]]
 V=[sum(1<<j for j in v)for h in S for v in [T[h][2]]]
 try:
  from z3 import Solver,Bool,Or,And,Xor,Not
  # Enumerate masks only for small support. For larger support the primary rank-screen marks none.
  if len(S)>20:return None
  # Brute partitions are sound on this tiny model and constitute a check of the necessary condition.
  w=len(S)
  for z in range(1<<w):
   P={};Q={}
   for i in range(w):
    if z>>i&1:put(U[i],P)
    else:put(V[i],Q)
   if len(P)+len(Q)==w:return True
  return False
 except ImportError:return None
model=[];out=[];status='incomplete'
for l in text.splitlines():
 if l in ('s UNSATISFIABLE','s SATISFIABLE','s UNKNOWN'):
  status=l[2:].lower()
 if not l.startswith('v '):continue
 model.extend(map(int,l.split()[1:]))
 if len(model)!=ofs+m+1 or model[-1]:continue
 assert set(map(abs,model[:-1]))==set(range(1,ofs+m+1))
 P=set(t for t in model if t>0);model=[]
 u=[j for j,i in A.items()if i in P];v=[j for j,i in B.items()if i in P];h=[i for i in range(m)if ofs+i+1 in P]
 assert len(h)>=a.weight and u and v
 X=set()
 for j in h:X.symmetric_difference_update(itertools.product(T[j][1],T[j][2]))
 assert X==set(itertools.product(u,v))
 out.append(dict(first=u,second=v,anchors=[T[j][0]for j in h],matsparsity=matroid_union(h)))
print(a.block,a.axis,'status',status,'exact heavy atoms',len(out),'weights',[len(Q['anchors'])for Q in out],flush=True)
with base.with_suffix('.json').open('x')as f:json.dump(dict(status=status,verified_solutions=out,profile=[a.block,a.axis,a.weight],scope='Rank-one projected dyads with sufficient Hamming weight; no exact rank312 solution claimed.'),f,indent=2);f.write('\n')
