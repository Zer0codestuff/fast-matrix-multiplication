"""Independent rank-one catalogue audit, dual reduced equations and a CNF-only backend."""
import collections,itertools,sys,json,time,argparse
sys.path.insert(0,'../astra-F/sat-local/vendor')
from pysat.solvers import Cadical195
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('block',type=int);p.add_argument('axis',type=int)
p.add_argument('--conflicts',type=int,default=800000);a=p.parse_args()
H=json.load(open(f'FMM-A735-full-physical-raw-rankone-axis{a.axis}-min1-seed2.json'));assert H['status']=='unsatisfiable'
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
s,t=['uvw'[i]for i in range(3)if i!=a.axis]
R=[(i,[j for j,x in enumerate(u)if x%2],[j for j,x in enumerate(v)if x%2])for i,(u,v)in enumerate(zip(O[s],O[t]))]
def mask(L):return sum(1<<j for j in L)
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def perm(V):
 return sorted(set(itertools.chain.from_iterable(V)))
LL=perm(u for h,u,v in R);RR=perm(v for h,u,v in R);d=len(LL);e=len(RR)
D={u:i for i,u in enumerate(LL)};E={u:i for i,u in enumerate(RR)}
T={h:mask(D[i]*e+E[j]for i,j in itertools.product(u,v))for h,u,v in R}
def pair(u,v):return mask(D[i]*e+E[j]for i,j in itertools.product(u,v))
Q={}
# Low-bit pivots, reverse anchored dictionary order, explicitly track physical coefficients.
for j,(h,x) in enumerate(reversed(list(T.items()))):
 c=1<<h
 while x:
  k=(x&-x).bit_length()-1
  if k not in Q:Q[k]=(x,c);break
  y,b=Q[k];x^=y;c^=b
 assert x
P={}
for k,(x,c) in sorted(Q.items(),reverse=True):
 for j,(y,v) in P.items():
  if x>>j&1:x^=y;c^=v
 P[k]=(x,c)
S=collections.defaultdict(list);used=set()
for k,(x,c) in P.items():
 for j in bits(x):used.add(j)
 for j in bits(x^(1<<k)):S[j].append(k)
L=[];N=d+e;Z={}
def fresh():
 global N
 N+=1;return N
for i,j in itertools.product(range(d),range(e)):
 x=i+1;y=d+j+1;k=i*e+j
 if k not in used:L.append([-x,-y]);continue
 z=fresh();Z[k]=z;L.extend([[-z,x],[-z,y],[-x,-y,z]])
def parity(Q):
 V=list(Q)
 while len(V)>1:
  W=[]
  for j in range(0,len(V)-1,2):
   x,y=V[j:j+2];z=fresh();L.extend([[x,y,-z],[-x,-y,-z],[x,-y,z],[-x,y,z]]);W.append(z)
  if len(V)%2:W.append(V[-1])
  V=W
 L.append([-V[0]])
for k,W in S.items():parity([Z[k],*[Z[j]for j in W]])
L.append(list(range(1,1+d)));L.append(list(range(1+d,1+d+e)))
seen=set()
for A in H['verified_solutions']:
 u,v=A['first'],A['second'];x=pair(u,v);c=0
 for k,(y,w) in P.items():
  if x>>k&1:x^=y;c^=w
 assert not x and list(bits(c))==A['anchors']
 J=[D[i]+1 for i in u]+[d+E[j]+1 for j in v];u=mask(J);assert u not in seen;seen.add(u)
 S1=set(J);L.append([-j if j in S1 else j for j in range(1,1+d+e)])
path=Path(f'FMM-A740-independent-full-physical-raw-rankone-axis{a.axis}')
with path.with_suffix('.cnf').open('x')as file:
 print('p cnf',N,len(L),file=file)
 for z in L:print(*z,0,file=file)
t0=time.monotonic()
with Cadical195(bootstrap_with=L)as s:
 s.conf_budget(a.conflicts);out=s.solve_limited();stats=s.accum_stats();model=s.get_model()if out else None
cand=None
if out:
 J=set(x for x in model[:d+e]if x>0)
 u=[x for i,x in enumerate(LL)if i+1 in J];v=[x for i,x in enumerate(RR)if d+i+1 in J];x=pair(u,v);c=0
 for k,(y,w) in P.items():
  if x>>k&1:x^=y;c^=w
 assert not x and u and v
 cand=dict(first=u,second=v,anchors=list(bits(c)))
R0=dict(block=a.block,axis=a.axis,variable_count=N,clauses=len(L),all_catalogued_atoms_verified=len(seen),satisfiable_unlisted=out,stats=stats,candidate=cand,elapsed_seconds=time.monotonic()-t0)
print(R0,flush=True)
with path.with_suffix('.json').open('x')as file:json.dump(R0,file,indent=2);file.write('\n')
