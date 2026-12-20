"""Find a family of separable retractions covering all possible single edited paired factors."""
import sys,json,time,argparse,collections
from pathlib import Path
from fractions import Fraction
sys.path.insert(0,'../astra-F/sat-local/vendor')
from pysat.solvers import Cadical195
p=argparse.ArgumentParser();p.add_argument('block',type=int);p.add_argument('axis',type=int);p.add_argument('--seconds',type=int,default=80);p.add_argument('--conflicts',type=int,default=25000);a=p.parse_args()
A=json.load(open('FMM-A506-odd-denominator-four-core-alignment.json'));O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));Q=json.load(open(A['source']))
P=[[[int(Fraction(x))for x in q]for q in row]for row in A['global_lift']]
b=a.block;U=P[0][6*b:6*b+6]; W=P[2][6*b:6*b+6]
V=P[1][9*b:9*b+9]if b<3 else [[sum(P[1][9*i+j][k]for i in range(3))for k in range(63)]for j in range(9)]
T=(W,V,U);I=[j for j in range(313)if j not in Q['cores'][a.block]['slots']];dim=[len(W[0]),len(V[0]),len(U[0])];K=[k for k in range(3)if k!=a.axis]
def mask(X):return sum(1<<j for j,x in enumerate(X)if x%2)
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def basis(F):
 H={}
 for i,x in enumerate(map(mask,F)):
  t=1<<i
  while x:
   k=x.bit_length()-1
   if k not in H:H[k]=(x,t);break
   p,q=H[k];x^=p;t^=q
  assert x
 return H
def reduce(x,H):
 t=0
 for k,(p,q) in sorted(H.items(),reverse=True):
  if x>>k&1:x^=p;t^=q
 return x,t
N=0;L=[];Mp=[];RT=[]
for k in K:
 n=len(T[k]);B=basis(T[k]);D={}
 for i in range(dim[k]):
  if i not in B:D[i]=list(range(N+1,N+n+1));N+=n
 Mp.append(D);RT.append([reduce(mask(O['uvw'[k]][i]),B)for i in I])
F=f'FMM-A710-global-separable-retraction-block{a.block}-axis{a.axis}-slack0-seed2.xcnf'
with open(F)as f:
 _,_,rawmax,_=next(f).split();rawmax=int(rawmax)
 dx=[len(T[k])for k in K];sel={(j,k):N+1+j*(2+sum(dx))+(0 if k==0 else 1+dx[0])for j in range(len(I))for k in range(2)}
 M=rawmax
 for l in f:
  if not l.startswith('x'):L.append(list(map(int,l.split()[:-1])));continue
  # CryptoMiniSat's signed-XOR XCNF line demands odd parity.
  V=list(map(int,l[1:].split()[:-1]))
  while len(V)>1:
   R=[]
   for i in range(0,len(V)-1,2):
    x,y=V[i:i+2];M+=1;z=M;L.extend([[x,y,-z],[-x,-y,-z],[x,-y,z],[-x,y,z]]);R.append(z)
   if len(V)%2:R.append(V[-1])
   V=R
  L.append(V)
t0=time.monotonic();uncovered=set(sel);unsat=set();pending=set();R=[]
def xsum(V):
 r=0
 for x in V:r^=x
 return r
with Cadical195(bootstrap_with=L)as s:
 W0=json.load(open(f'FMM-A710-global-separable-retraction-block{a.block}-axis{a.axis}-slack0-seed2.json'))['witness'];assert W0
 R0=[{int(i):mask(w)for i,w in M.items()}for M in W0['retractions']]
 cov={(j,k)for k in range(2)for j,(q,v)in enumerate(RT[k])if xsum(R0[k][i]for i in bits(q))==v}
 assert all((j,0)in cov or (j,1)in cov for j in range(len(I)))
 uncovered-=cov
 R.append(dict(goal=None,new=len(cov),neutralized=[[I[j]for j,i in sorted(cov)if i==k]for k in range(2)],native_projection_free_values=R0))
 phases=[]
 for i in range(2):
  for j,vars in Mp[i].items():
   for k,v in enumerate(vars):phases.append(v if R0[i][j]>>k&1 else -v)
 s.set_phases(phases)
 while uncovered-unsat-pending and time.monotonic()-t0<a.seconds:
  g=min(uncovered-unsat-pending)if R else None
  s.conf_budget(a.conflicts);z=s.solve_limited(assumptions=[]if g is None else [sel[g]])
  if z is None:
   if g is None:break
   pending.add(g);continue
  if z is False:
   if g is None:break
   unsat.add(g);continue
  M=set(x for x in s.get_model()if x>0)
  V=[[i,mask([j in M for j in Z])]for P in Mp for i,Z in P.items()]
  re=[{i:mask([j in M for j in Z])for i,Z in Q.items()}for Q in Mp]
  cov={(j,k)for k in range(2)for j,(q,v)in enumerate(RT[k])if xsum(re[k][i]for i in bits(q))==v}
  assert all((j,0)in cov or (j,1)in cov for j in range(len(I)))and(g is None or g in cov)
  new=cov&uncovered;assert new
  uncovered-=new
  R.append(dict(goal=None if g is None else [I[g[0]],K[g[1]]],new=len(new),neutralized=[[I[j]for j,i in sorted(cov)if i==k]for k in range(2)],native_projection_free_values=re))
  print('model',len(R),'new',len(new),'remaining',len(uncovered),'impossible',len(unsat),'pending',len(pending),flush=True)
 stats=s.accum_stats()
print('RESULT',b,a.axis,'covered',len(sel)-len(uncovered),'explicitly impossible',len(unsat),'unresolved',len(uncovered-unsat),'matrices',len(R),flush=True)
with open(f'FMM-A731-seeded-one-edited-anchor-cover-block{b}-axis{a.axis}.json','x')as file:
 json.dump(dict(block=b,axis=a.axis,verified_possible_assumptions=len(sel)-len(uncovered),
  impossible_assumptions=[[I[j],K[k]]for j,k in sorted(unsat)],remaining_assumptions=[[I[j],K[k]]for j,k in sorted(uncovered-unsat)],
  retraction_family=R,stats=stats),file,separators=(',',':'));file.write('\n')
