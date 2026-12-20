"""Odd-characteristic exact minrank search; no assumption carried over from F2."""
import argparse,collections,itertools,json,sys,time
from pathlib import Path
sys.path.insert(0,'../astra-F/sat-local/vendor')
from pysat.solvers import Cadical195
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('members',nargs='+',type=int)
p.add_argument('--conflicts',type=int,default=80000);a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));r=len(a.members)-1;Z='uvw'[a.axis]
k,l=[i for i in range(3)if i!=a.axis];u,v='uvw'[k],'uvw'[l];d,e=len(O[u][0]),len(O[v][0]);L=[];N=0
T0=list(zip(*([[tuple(x%3 for x in v)for v in O[p]]for p in 'uvw'])));n=len(T0);assert n==313;z0=T0[a.members[0]][a.axis]
pos=next(j for j,x in enumerate(z0)if x);sc=[T0[i][a.axis][pos]*pow(z0[pos],-1,3)%3 for i in a.members]
assert all(tuple(s*x%3 for x in z0)==T0[i][a.axis]and s for i,s in zip(a.members,sc))
def fresh():
 global N
 N+=1;return N
def trit():
 V=tuple(fresh()for _ in range(3));L.append(V);L.extend((-x,-y)for x,y in itertools.combinations(V,2));return V
Q0=trit();L.append([Q0[0]])
S={};P={}
def add(x,y):
 if x==Q0:return y
 if y==Q0:return x
 if x==y:return (x[0],x[2],x[1])
 key=tuple(sorted([x,y]))
 if key in S:return S[key]
 z=trit();L.extend((-x[i],-y[j],z[(i+j)%3])for i,j in itertools.product(range(3),repeat=2));S[key]=z;return z
def mul(x,y):
 if x==Q0 or y==Q0:return Q0
 key=tuple(sorted([x,y]))
 if key in P:return P[key]
 z=trit();L.extend((-x[i],-y[j],z[i*j%3])for i,j in itertools.product(range(3),repeat=2));P[key]=z;return z
def sum3(V):
 if not V:return Q0
 while len(V)>1:
  W=[add(x,y)for x,y in zip(V[::2],V[1::2])]
  if len(V)%2:W.append(V[-1])
  V=W
 return V[0]
U=[[trit()for _ in range(d)]for _ in range(r)];V=[[trit()for _ in range(e)]for _ in range(r)]
C=[trit()for _ in range(n)];E=collections.defaultdict(list)
for h,t0 in enumerate(T0):
 for (i,x),(j,y)in itertools.product(enumerate(t0[k]),enumerate(t0[l])):
  w=x*y%3
  if w:E[i,j].append(C[h]if w==1 else (C[h][0],C[h][2],C[h][1]))
for h,s in zip(a.members,sc):L.append([C[h][s]])
for i,j in itertools.product(range(d),range(e)):
 W=[mul(U[t][i],V[t][j])for t in range(r)]+[(p[0],p[2],p[1])for p in E[i,j]]
 z=sum3(W);L.append([z[0]])
stem=f'FMM-A755-GF3-common-free{a.axis}-H{"-".join(map(str,a.members))}-r{r}';f=Path(stem)
with f.with_suffix('.cnf').open('x')as file:
 print('p cnf',N,len(L),file=file)
 for z in L:print(*z,0,file=file)
t0=time.monotonic()
with Cadical195(bootstrap_with=L)as solver:
 solver.conf_budget(a.conflicts);out=solver.solve_limited();stats=solver.accum_stats();model=solver.get_model()if out else None
ans=None
if out:
 B=set(x for x in model if x>0)
 def cv(tri):
  X=[j for j,v in enumerate(tri)if v in B];assert len(X)==1;return X[0]
 X0,Y0=[[tuple(map(cv,F))for F in R]for R in [U,V]];C0=list(map(cv,C))
 assert all(sum(x[i]*y[j]for x,y in zip(X0,Y0))%3==sum(t[k][i]*t[l][j]*c for t,c in zip(T0,C0))%3 for i,j in itertools.product(range(d),range(e)))
 terms=[]
 for h,t0 in enumerate(T0):
  if h in a.members:continue
  t=list(t0);t[a.axis]=tuple((a0-C0[h]*b0)%3 for a0,b0 in zip(t0[a.axis],z0))
  if all(any(v)for v in t):terms.append(t)
 for x,y in zip(X0,Y0):
  if any(x)and any(y):
   V0=[None]*3;V0[k]=x;V0[l]=y;V0[a.axis]=z0;terms.append(V0)
 W=collections.Counter()
 for T0 in terms:
  for (i,x),(j,y),(k0,z)in itertools.product(*[[(i,v)for i,v in enumerate(w)if v]for w in T0]):W[i,j,k0]+=x*y*z
 truth={(7*i+k0,9*k0+j,7*j+i):1 for i,k0,j in itertools.product(range(7),range(7),range(9))}
 assert {k:x%3 for k,x in W.items()if x%3}==truth
 ans=dict(coefficient_vector=C0,paid_first=X0,paid_second=Y0,exact_GF3_rank=len(terms))
 if len(terms)<313:
  D=dict(n=O['n'],m=len(terms))
  for i,s in enumerate('uvw'):D[s]=[list(v[i])for v in terms]
  with open(stem+f'-GF3-exact{len(terms)}.json','x')as file:json.dump(D,file,separators=(',',':'));file.write('\n')
print(a.axis,a.members,'tested rank',r,'satisfiable',out,'candidate',None if not ans else ans['exact_GF3_rank'],'conflicts',stats['conflicts'],flush=True)
with f.with_suffix('.json').open('x')as file:json.dump(dict(satisfiable=out,axis=a.axis,members=a.members,paid=r,answer=ans,elapsed=time.monotonic()-t0,stats=stats),file,indent=2);file.write('\n')
