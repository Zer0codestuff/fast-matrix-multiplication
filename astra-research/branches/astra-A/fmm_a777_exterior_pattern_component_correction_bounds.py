"""Small common exterior corrections: exact singleton matching and separated component bounds."""
import json,itertools,collections,argparse
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('axis',type=int,default=1);a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));s,t=[i for i in range(3)if i!=a.axis]
F=json.load(open(f'FMM-A765-full-critical-grade-span-axis{a.axis}-seed2.json'));assert F['status']=='unsatisfiable'
D=[49,63,63];n=313;e=D[t]
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
def pair(u,v):return sum(v<<(i*e)for i in bits(u))
def xsum(G):
 x=0
 for u in G:x^=u
 return x
def basis(V):
 B={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=v;break
   v^=B[i]
 return B
def red(x,B):
 for k,v in sorted(B.items(),reverse=True):
  if x>>k&1:x^=v
 return x
def ker(W):
 C={};K=[]
 for j,w in enumerate(W):
  x=1<<j
  while w:
   i=w.bit_length()-1
   if i not in C:C[i]=(w,x);break
   u,y=C[i];w^=u;x^=y
  if not w:K.append(x)
 return K
T0=list(zip(*(list(map(bt,O[p]))for p in 'uvw')));R=[pair(v[s],v[t])for v in T0]+[int(x,16)for x in F['grade_basis']]
A=[(int(u),int(v),int(c))for u,v,c in F['known_atoms']+F['new_atoms']];assert all(pair(u,v)==xsum(R[i]for i in bits(x))for u,v,x in A)
G=collections.defaultdict(list);S=[]
for u,v,c in A:
 if c>>n:G[c>>n].append((u,v,c))
 else:S.append((u,v,c))
assert len(G)==3
P=list(range(n))
def root(i):
 while P[i]!=i:i=P[i]
 return i
for u,v,x in S:
 B=list(bits(x));r=root(B[0])
 for j in B[1:]:P[root(j)]=r
C=collections.defaultdict(list)
for i in range(n):C[root(i)].append(i)
once={pair(u,v)for u,v,c in S};twice={x^y for x,y in itertools.combinations(once,2)}
def affordable(m,q):
 return not m or m in once or (q>=2 and m in twice)or(q>=3 and any(m^x in twice for x in once))
def covers(p,Q):return all(p[0]==q[0]or p[1]==q[1]for q in Q)
def match(Q):return all(x[0]!=y[0]and x[1]!=y[1]for x,y in itertools.combinations(Q,2))
def allsets(Q):
 for k in range(1,len(Q)+1):
  for g in itertools.combinations(Q,k):
   if match(g):yield g
z0=next(k for k,g in G.items()if len(g)==1);u0,v0=[k for k in G if k!=z0];p0=G[z0][0]
def compatible_singletons(R,d):
 # Exact maximum number of equations c·Y=z that can hold simultaneously.
 # An optimum has a basis of matched coefficient forms; enumerate this basis and the observed right sides.
 if not R:return 0
 M=list(R);best=0
 for t in range(1,min(d,len(M))+1):
  for I in itertools.combinations(M,t):
   B0={}
   for j,x in enumerate(I):
    c=1<<j
    while x:
     i=x.bit_length()-1
     if i not in B0:B0[i]=x,c;break
     y,v=B0[i];x^=y;c^=v
   if len(B0)!=t:continue
   J=[]
   for x in M:
    y=0;q=x
    for v,(u,w)in sorted(B0.items(),reverse=True):
     if q>>v&1:q^=u;y^=w
    if not q:J.append((x,y))
   for V in itertools.product(*(R[i] for i in I)):
    x=sum(R[i].get(xsum(V[j]for j in bits(c)),0)for i,c in J)
    best=max(best,x)
 return best
L=[];absorb=0
for A0,B0 in itertools.product(allsets(G[u0]),allsets(G[v0])):
 if any(affordable(pair(*p[:2])^pair(*q[:2])^pair(*p0[:2]),1+(p in A0)+(q in B0))
       for p,q in itertools.product(G[u0],G[v0]) if covers(p,A0)and covers(q,B0)):
  absorb+=1;continue
 EH=list(A0)+list(B0)+[p0]
 K=ker([x>>n for u,v,x in EH]);L0=[xsum(EH[i][2]&((1<<n)-1)for i in bits(v))for v in K];d=len(K)
 M=collections.defaultdict(collections.Counter);others=[]
 for J in C.values():
  B0=mask(J);K0=[w&B0 for w in L0];rk=len(basis(K0))
  if not rk:continue
  if len(J)==1:
   j=J[0];c=mask(i for i,w in enumerate(K0)if w)
   M[c][T0[j][a.axis]]+=1
  else:
   Q=basis(K0);V=[red(mask(i for i in J if T0[i][a.axis]>>j&1),Q)for j in range(D[a.axis])]
   r0=len(basis(V));deficit=len(J)-r0
   # Count of added raw dictionary basis atoms sufficient to supply all projected corrections.
   J0=sorted(K0,key=int.bit_count);RT=[]
   for x in J0:
    if len(basis(RT+[x]))>len(RT):RT.append(x)
   cost=sum(x.bit_count()for x in RT)
   others.append(dict(ids=J,correction_rank=rk,residual_target_rank=r0,credit=min(deficit,cost)))
 delta=compatible_singletons(M,d);u=delta+sum(x['credit']for x in others)
 rec=dict(external=[list(p[:2])for p in EH],count=len(EH),correction_masks=[str(v)for v in L0],singleton_max_saving=delta,
  nontrivial_allowance=others,upper_saving=u,closed=u<=len(EH))
 print('pattern',len(A0),len(EH)-len(A0)-1,'degree',d,'singleton',delta,'other allowance',u-delta,'needs',len(EH)+1,'closed',rec['closed'],flush=True)
 L.append(rec)
print('RESULT',a.axis,'absorbed',absorb,'tested',len(L),'closed',sum(q['closed']for q in L),flush=True)
with open(f'FMM-A777-exterior-pattern-component-bounds-free{a.axis}.json','x')as file:json.dump(dict(axis=a.axis,absorbed=absorb,cases=L),file,separators=(',',':'));file.write('\n')
