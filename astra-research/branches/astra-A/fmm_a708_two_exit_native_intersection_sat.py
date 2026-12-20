"""Enumerate or find irreducible projected rank-two grades; every result rechecked in physical pairs."""
import json,itertools,collections,argparse,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('block',type=int);p.add_argument('axis',type=int)
p.add_argument('--weight',type=int,default=9);p.add_argument('--seconds',type=int,default=120);p.add_argument('--maxsol',type=int,default=30);p.add_argument('--seed',type=int,default=2)
a=p.parse_args()
F=next(c for c in json.load(open('FMM-A693-dyad-one-wing-independent-bit.json'))if(c['block'],c['free_axis'])==(a.block,a.axis));T=F['reduced_anchor_pair_factors'];m=len(T)
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));s,t=['uvw'[i]for i in range(3)if i!=a.axis]
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def mask(L):return sum(1<<j for j in L)
def rank(L):
 E={}
 for v in L:
  while v:
   i=v.bit_length()-1
   if i not in E:E[i]=v;break
   v^=E[i]
 return len(E)
coords=[sorted(set(itertools.chain.from_iterable(x[j]for x in T)))for j in [1,2]];d,e=map(len,coords);A,B=[{u:i for i,u in enumerate(U)}for U in coords]
D=[mask(A[i]*e+B[j]for i,j in itertools.product(u,v))for h,u,v in T]
Q={}
for i,x in enumerate(D):
 c=1<<i
 while x:
  k=x.bit_length()-1
  if k not in Q:Q[k]=(x,c);break
  y,b=Q[k];x^=y;c^=b
 assert x
R={}
for j,(x,c) in sorted(Q.items()):
 for u,(y,v) in R.items():
  if x>>u&1:x^=y;c^=v
 R[j]=(x,c)
Non=[j for j in range(d*e)if j not in R]
DU=collections.defaultdict(list);CU=collections.defaultdict(list)
for j,(x,c) in R.items():
 for k in bits(x^(1<<j)):DU[k].append(j)
 for k in bits(c):CU[k].append(j)
def qu(x):
 c=0
 for j,(y,b) in R.items():
  if x>>j&1:x^=y;c^=b
 return x,c
N=0;L=[];X=[]
def fresh():
 global N
 N+=1;return N
def AND(x,y):
 z=fresh();L.extend([[-z,x],[-z,y],[z,-x,-y]]);return z
def OR(x,y):
 z=fresh();L.extend([[z,-x],[z,-y],[-z,x,y]]);return z
def parity(z,vs):
 X.append([-z,*vs])
def newpar(vs):
 z=fresh();parity(z,vs);return z
U=[[fresh()for _ in range(d)]for _ in range(2)];V=[[fresh()for _ in range(e)]for _ in range(2)];ofa=N
for w in U+V:L.append(w)
def distinct(w,z):L.append([newpar(v)for v in zip(w,z)])
distinct(*V)
# Canonical reduced ordered basis of the first factor plane: first leading pivot before second,
# and the second leading pivot zero in first vector. Eliminates all six GL2 copies.
p1=fresh();p2=fresh();L.extend([[-p1],[-p2]])
for x,y in zip(*U):
 L.extend([[-y,p2,p1],[-y,p2,-x]])
 p1=OR(p1,x);p2=OR(p2,y)
XY=[[AND(U[aa][i],V[bb][j])for i,j in itertools.product(range(d),range(e))]for aa,bb in [(0,0),(0,1),(1,0),(1,1)]]
M={k:newpar([XY[0][k],XY[3][k]])for k in range(d*e)}
for k in Non:X.append([-M[k],*[M[j]for j in DU[k]]])
# Three possibilities for a split into two rank-ones over F2.
# Representatives first=x1*y1, second=x1*(y1+y2), third=(x1+x2)*y1.
Y=[[newpar([Z[k],*[Z[j]for j in DU[k]]])for k in Non]for Z in XY[:3]]
L.append(Y[0]);L.append([newpar(w)for w in zip(Y[0],Y[1])]);L.append([newpar(w)for w in zip(Y[0],Y[2])])
c=[newpar([M[j]for j in CU[k]])for k in range(m)]
# Exact stricter witness: three independent native vectors in the raw column space on each axis.
# Given L=sum_h c_h a_h⊗b_h, a test vector contracts fixed b_h before the Boolean AND with c_h.
def fixedxor(v):
 return newpar(v)
def min_intersect(p,q,side):
 R0=len(O[p][0]);C0=len(O[q][0]);cert=[]
 # The native coordinate mask can be read from the canonical quotient pivots: coordinates
 # never lit by quotient vectors are candidates, but we instead verify full raw independence.
 for l in range(3):
  v=[fresh()for _ in range(C0)]
  H=[AND(c[h],fixedxor([v[j]for j,w in enumerate(O[q][i])if w%2]))for h,(i,u,w) in enumerate(T)]
  for i in coords[side]:
   z=newpar([H[h]for h,t0 in enumerate(T)if i in t0[side+1]])
   L.append([-z])
  W=[newpar([H[h]for h,(i,u,w) in enumerate(T)if O[p][i][j]%2])for j in range(R0)]
  cert.append(W)
 # With all outputs ambient-native, an explicit left inverse proves the three independent.
 for i in range(3):
  selector=[fresh()for _ in range(R0)]
  for j,w in enumerate(cert):
   z=newpar([AND(k,l)for k,l in zip(selector,w)])
   L.append([z if i==j else -z])
min_intersect(s,t,0);min_intersect(t,s,1)
C={}
for i in range(1,len(c)+1):
 for j in range(1,min(i,a.weight)+1):
  z=fresh();C[i,j]=z;p0=C.get((i-1,j));p1=C.get((i-1,j-1));x=c[i-1]
  L.append((-z,p0,x)if p0 else (-z,x))
  if j>1:L.append((-z,p0,p1)if p0 else(-z,p1))
L.append([C[m,a.weight]])
f=Path(f'FMM-A708-three-native-both-sides-block{a.block}-axis{a.axis}-min{a.weight}-seed{a.seed}')
with f.with_suffix('.xcnf').open('x')as file:
 print('p cnf',N,len(L)+len(X),file=file)
 for z in L:print(*z,0,file=file)
 for z in X:print('x'+str(z[0]),*z[1:],0,file=file)
cmd=['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(a.seconds),'--random',str(a.seed),'--verb','0','--sampling',','.join(map(str,range(1,ofa+1))),'--onlysampling','--maxsol',str(a.maxsol),str(f.with_suffix('.xcnf'))]
try:
 z=subprocess.run(cmd,capture_output=True,text=True,timeout=a.seconds+10);text=z.stdout+z.stderr
except subprocess.TimeoutExpired as e:text=(e.stdout or b'').decode()+'\nTIMEOUT\n'
with f.with_suffix('.log').open('x')as file:file.write(text)
model=[];out=[];status='incomplete';seen=set()
for l in text.splitlines():
 if l in ('s UNSATISFIABLE','s SATISFIABLE','s UNKNOWN'):status=l[2:].lower()
 if not l.startswith('v '):continue
 model.extend(map(int,l.split()[1:]))
 if len(model)!=ofa+1 or model[-1]:continue
 P=set(x for x in model if x>0);model=[]
 x,y=[mask(i for i,j in enumerate(W)if j in P)for W in U];u,v=[mask(i for i,j in enumerate(W)if j in P)for W in V]
 assert x and y and x!=y and u and v and u!=v
 def pair(x,u):return mask(i*e+j for i,j in itertools.product(bits(x),bits(u)))
 r,c0=qu(pair(x,u)^pair(y,v));assert not r and c0.bit_count()>=a.weight
 assert all(qu(w)[0]for w in [pair(x,u),pair(x,u^v),pair(x^y,u)])
 assert c0 not in seen;seen.add(c0)
 H=[T[i][0]for i in bits(c0)]
 raw=[0]*len(O[s][0])
 for i in H:
  q=mask(k for k,w in enumerate(O[t][i])if w%2)
  for j,w in enumerate(O[s][i]):
   if w%2:raw[j]^=q
 # Independent rank check for both native intersections.
 RAW=[[0]*len(O[s][0]),[0]*len(O[t][0])]
 QUT=[RAW[0].copy(),RAW[1].copy()]
 hs={j:(a0,b0)for j,a0,b0 in T}
 for h in H:
  u0=mask(j for j,w in enumerate(O[s][h])if w%2);v0=mask(j for j,w in enumerate(O[t][h])if w%2)
  u1=mask(hs[h][0]);v1=mask(hs[h][1])
  for j in bits(u0):RAW[0][j]^=v0;QUT[0][j]^=v1
  for j in bits(v0):RAW[1][j]^=u0;QUT[1][j]^=u1
 rp=[rank(Z)for Z in RAW];assert rp[0]==rp[1]==rank(raw)
 ext=[rank(Z)for Z in QUT];native=[r-e for r,e in zip(rp,ext)];assert min(native)>=3
 out.append(dict(native_intersections=native,ext_ranks=ext,first=[[coords[0][j]for j in bits(z)]for z in [x,y]],second=[[coords[1][j]for j in bits(z)]for z in [u,v]],anchor_support=H,raw_rank=rank(raw)))
print(a.block,a.axis,status,'models',len(out),'weights/raw rank',[(len(X['anchor_support']),X['raw_rank'])for X in out],flush=True)
with f.with_suffix('.json').open('x')as file:json.dump(dict(status=status,profile=[a.block,a.axis,a.weight],solutions=out),file,indent=2);file.write('\n')
