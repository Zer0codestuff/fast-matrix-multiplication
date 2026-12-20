"""Pure Boolean partition, with exact linear-matroid native-span conflict clauses (F2 or Q)."""
import argparse,json,collections,itertools,time,sys,math
from fractions import Fraction
from pathlib import Path
sys.path.insert(0,'../astra-F/sat-local/vendor')
from pysat.solvers import Cadical195
p=argparse.ArgumentParser();p.add_argument('block',type=int);p.add_argument('axis',type=int);p.add_argument('--field',choices=['Q','F2'],default='F2')
p.add_argument('--seconds',type=int,default=60);p.add_argument('--rounds',type=int,default=4000);a=p.parse_args()
A=json.load(open('FMM-A506-odd-denominator-four-core-alignment.json'));O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));Q=json.load(open(A['source']))
P=[[[int(Fraction(x))for x in q]for q in row]for row in A['global_lift']]
b=a.block;U=P[0][6*b:6*b+6]; W=P[2][6*b:6*b+6]
V=P[1][9*b:9*b+9]if b<3 else [[sum(P[1][9*i+j][k]for i in range(3))for k in range(63)]for j in range(9)]
T=(W,V,U);I=[j for j in range(313)if j not in Q['cores'][a.block]['slots']];dim=[len(W[0]),len(V[0]),len(U[0])]
K=[i for i in range(3)if i!=a.axis];m=len(I);LOWER=a.field=='F2'
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def mask(V):return sum(1<<j for j,x in enumerate(V)if x%2)
def quot2(F,D):
 H={}
 for x in map(mask,F):
  while x:
   k=x.bit_length()-1
   if k not in H:H[k]=x;break
   x^=H[k]
  assert x
 def rem(V):
  x=mask(V);y=x
  for k,v in sorted(H.items(),reverse=True):
   if x>>k&1:x^=v
  return x,y^x
 return [rem(v)for v in D]
def conflicts2(J,S):
 B={};out=[]
 for j in J:
  q,u=S[j];c=1<<j
  while q:
   i=q.bit_length()-1
   if i not in B:B[i]=(q,u,c);break
   x,y,t=B[i];q^=x;u^=y;c^=t
  if not q and u:out.append(tuple(bits(c)))
 return out
def sadd(X,Y,s):
 for j,v in Y.items():
  w=X.get(j,0)+s*v
  if w:X[j]=w
  elif j in X:del X[j]
def norm(V):
 return {j:Fraction(w)for j,w in enumerate(V)if w}
def qprim(X):
 if not X:return {}
 g=math.lcm(*(x.denominator for x in X.values()));Y={j:int(w*g)for j,w in X.items()};d=math.gcd(*Y.values())
 return {j:w//d for j,w in Y.items()}
def quotQ(F,D):
 H={}
 for V in F:
  x=norm(V)
  for k,w in sorted(H.items()):
   if k in x:sadd(x,w,-x[k])
  j=min(x);c=x[j];H[j]={k:w/c for k,w in x.items()}
 def rem(V):
  y=norm(V);x=y.copy()
  for k,w in sorted(H.items()):
   if k in x:sadd(x,w,-x[k])
  z=y.copy();sadd(z,x,-1)
  # Common rescale is optional; use raw exact pieces to preserve coupled coefficients.
  return x,z
 return [rem(v)for v in D]
def conflictsQ(J,S):
 B={};O=[]
 for j in J:
  v,w=(x.copy()for x in S[j]);c={j:Fraction(1)}
  while v:
   i=min(v);x=v[i]
   if i not in B:B[i]=[{k:z/x for k,z in y.items()}for y in (v,w,c)];break
   z,u,t=B[i]
   sadd(v,z,-x);sadd(w,u,-x);sadd(c,t,-x)
  if not v and w:O.append(tuple(sorted(c)))
 return O
def quick(S):
 R=collections.defaultdict(list);O=[]
 for i,(q,u) in enumerate(S):
  if not q:O.append((i,));continue
  if LOWER:R[q].append((i,u))
  else:
   v=q[min(q)];key=tuple(sorted((j,w/v)for j,w in q.items()));x=tuple(sorted((j,w/v)for j,w in u.items()));R[key].append((i,x))
 for W in R.values():
  for (i,u),(j,v) in itertools.combinations(W,2):
   if u!=v:O.append((i,j))
 return O
P0=quot2 if LOWER else quotQ;conf=conflicts2 if LOWER else conflictsQ
S=[P0(T[k],[O['uvw'[k]][j]for j in I])for k in K]
def clause(k,W):return tuple((j+1)*(-1 if k==0 else 1)for j in W)
t=time.monotonic();L=[clause(k,W)for k,ss in enumerate(S)for W in quick(ss)];Seen=set(L)
C=collections.Counter(map(len,L));satisfiable=None;ans=None;allstats=None
with Cadical195(bootstrap_with=L)as solver:
 for step in range(a.rounds):
  if time.monotonic()-t>a.seconds:break
  solver.conf_budget(30000);z=solver.solve_limited()
  if z is None:continue
  if z is False:satisfiable=False;break
  Y=solver.get_model();P1={x-1 for x in Y if x>0};cats=[sorted(P1),[j for j in range(m)if j not in P1]]
  # Variables absent from the clauses may be omitted by a built solver; default them to second.
  z0=[conf(J,S[k])for k,J in enumerate(cats)]
  if not any(z0):
   satisfiable=True;ans=[[I[j]for j in J]for J in cats];break
  for k,W in enumerate(z0):
   for j in W:
    f=clause(k,j)
    if f not in Seen:
     Seen.add(f);solver.add_clause(f);C[len(f)]+=1
  if step%100==99:print('step',step+1,'clauses',len(Seen),flush=True)
 allstats=solver.accum_stats()
print(b,a.axis,a.field,'satisfiable',satisfiable,'groups',None if ans is None else list(map(len,ans)),'cuts',len(Seen),'steps',step+1,'seconds',time.monotonic()-t,flush=True)
f=Path(f'FMM-A713-retraction-partition-block{a.block}-axis{a.axis}-{a.field}')
with f.with_suffix('.json').open('x')as file:json.dump(dict(field=a.field,block=b,axis=a.axis,satisfiable=satisfiable,chosen_anchor_partition=ans,steps=step+1,clause_histogram=C,stats=allstats),file,indent=2);file.write('\n')
with f.with_suffix('.cuts').open('x')as file:
 for clause in sorted(Seen):print(*clause,0,file=file)
