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
# Split the actual grade matroid into connected circuits. Independent triangle
# blocks have independent coefficient balancing equations for every free coordinate.
gg=sorted(G);K0=ker(gg);pp=list(range(len(gg)))
def rr(i):
 while pp[i]!=i:i=pp[i]
 return i
for k in K0:
 H=list(bits(k));p0=rr(H[0])
 for j in H[1:]:pp[rr(j)]=p0
UG=collections.defaultdict(list)
for i,g in enumerate(gg):UG[rr(i)].append(g)
assert all(len(D0)==3 and xsum(D0)==0 for D0 in UG.values())
Library=[]
for D0 in UG.values():
 assert all(any(covers(p,G[k])for p in G[k])for k in D0)
 z0=next(k for k in D0 if len(G[k])==1);u0,v0=[k for k in D0 if k!=z0];p0=G[z0][0]
 opts=[(0,[],[])];absorbed=0
 for A0,B0 in itertools.product(allsets(G[u0]),allsets(G[v0])):
  if any(affordable(pair(*p[:2])^pair(*q[:2])^pair(*p0[:2]),1+(p in A0)+(q in B0))
         for p,q in itertools.product(G[u0],G[v0]) if covers(p,A0)and covers(q,B0)):
   absorbed+=1;continue
  EH=list(A0)+list(B0)+[p0]
  K=ker([x>>n for u,v,x in EH]);L0=[xsum(EH[i][2]&((1<<n)-1)for i in bits(v))for v in K]
  opts.append((len(EH),L0,EH))
 print('triangle',D0,'absorbed',absorbed,'possible including inactive',len(opts),flush=True)
 Library.append(opts)
L=[];cnt=0;closed=0;stats=collections.Counter()
for U in itertools.product(*Library):
 ext=sum(q for q,V,E in U)
 if not ext:continue
 if cnt>=160000:break
 cnt+=1
 allK=[w for q,V,E in U for w in V]
 M=[collections.defaultdict(collections.Counter)for i in U];mixed=0;others=[]
 # Exact component quotient target-rank loss, with separate singleton compatibility
 # for each independent triangle. Mixed singleton rows contribute at most one each.
 for J in C.values():
  B0=mask(J);K0=[w&B0 for w in allK];rk=len(basis(K0))
  if not rk:continue
  if len(J)==1:
   j=J[0];A0=[(i,mask(k for k,w in enumerate(V)if w>>j&1))for i,(q,V,E)in enumerate(U)]
   A0=[(i,x)for i,x in A0 if x]
   if len(A0)!=1:mixed+=1;continue
   i,c=A0[0];M[i][c][T0[j][a.axis]]+=1
  else:
   Q=basis(K0);V=[red(mask(i for i in J if T0[i][a.axis]>>j&1),Q)for j in range(D[a.axis])]
   r0=len(basis(V));deficit=len(J)-r0
   J0=sorted(K0,key=int.bit_count);RT=[]
   for x in J0:
    if len(basis(RT+[x]))>len(RT):RT.append(x)
   cost=sum(x.bit_count()for x in RT)
   others.append(dict(ids=J,correction_rank=rk,residual_target_rank=r0,credit=min(deficit,cost)))
 delta=[compatible_singletons(M[i],len(V))for i,(q,V,E)in enumerate(U)];u=mixed+sum(delta)+sum(x['credit']for x in others)
 stats[ext,u]+=1
 if u<=ext:closed+=1;continue
 L.append(dict(triangles=[q for q,V,E in U],correction_masks=[[str(w)for w in V]for q,V,E in U],
  exterior_dyads=[[[str(u),str(v),str(x)]for u,v,x in E]for q,V,E in U],singleton_separate_max=delta,
  singleton_mixed_count=mixed,component_credits=others,upper_saving=u))
print('RESULT',a.axis,'tested',cnt,'closed',closed,'open',len(L),'hist',dict(stats),flush=True)
with open(f'FMM-A778-independent-triangle-correction-bounds-free{a.axis}.json','x')as file:json.dump(dict(axis=a.axis,triangle_counts=list(map(len,Library)),tested=cnt,closed=closed,remaining=L),file,separators=(',',':'));file.write('\n')
