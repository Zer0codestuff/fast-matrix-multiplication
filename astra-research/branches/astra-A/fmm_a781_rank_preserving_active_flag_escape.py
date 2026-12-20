"""Generate new exact 313 seeds with a provably different active paired span."""
import argparse,collections,itertools,json,time
p=argparse.ArgumentParser();p.add_argument('source');p.add_argument('packed');p.add_argument('--depth',type=int,default=1)
p.add_argument('--seconds',type=int,default=70);p.add_argument('--max-tests',type=int,default=300000);p.add_argument('--take',type=int,default=32)
a=p.parse_args()
F=json.load(open(a.source));P0=json.load(open(a.packed));O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
assert F['status']=='unsatisfiable'
ax=F['axis'];du,dv=[i for i in range(3)if i!=ax];D=[49,63,63]
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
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
def combspace(V):
 L=[0]
 for x in V:L+=list(y^x for y in L)
 return frozenset(L)
A=[tuple(map(int,t))for t in F['known_atoms']+F['new_atoms']];T0=list(zip(*(list(map(bt,O[p]))for p in 'uvw')))
truth={(7*i+k,9*k+j,7*j+i)for i,k,j in itertools.product(range(7),range(7),range(9))}
out=[];t0=time.monotonic();tests=0;found=None
for comp in P0['components']:
 co={i:j for j,i in enumerate(comp['coordinates'])};h=comp['original'];old=set(h);n=len(h)
 J=[(x,y,mask(co[i]for i in bits(c)),c>>313)for x,y,c in [A[i]for i in comp['atom_indices']]]
 free=[T0[i][ax]if i<313 else 0 for i in comp['coordinates']]
 YY=[mask(i for i,z in enumerate(free)if z>>j&1)for j in range(D[ax])]
 Y=basis(YY);q=n-len(Y)
 # Original 22-span quotient flag is 5D and contains the target.
 V0=list(basis(red(1<<co[i],Y)for i in h).values());assert len(V0)==q
 F0=combspace(V0)
 old_rows={xsum(V0[i]for i in bits(x)):x for x in range(1<<q)};assert set(old_rows)==set(F0)
 G=collections.defaultdict(list)
 for i,(u0,v0,x,c) in enumerate(J):G[red(x,Y)].append(i)
 W0=sorted(set(G)-F0)
 sub=set()
 if a.depth==1:
  for i in range(1,1<<q):sub.add(frozenset(v for v,x in old_rows.items()if not((x&i).bit_count()%2)))
 elif a.depth==2:
  for i,j in itertools.combinations(range(1,1<<q),2):
   sub.add(frozenset(v for v,x in old_rows.items()if not((x&i).bit_count()%2)and not((x&j).bit_count()%2)))
 else:raise ValueError(a.depth)
 done=set();ok=[];end=False
 for K in sorted(sub,key=lambda x:tuple(sorted(x))):
  for P in itertools.combinations(W0,a.depth):
   if tests>=a.max_tests or time.monotonic()-t0>a.seconds:end=True;break
   L=K
   for x in P:
    if x not in L:L|=frozenset(x^y for y in L)
   if len(L)!=(1<<q)or L in done:continue
   done.add(L);tests+=1
   I=[i for p in L for i in G.get(p,[])]
   if len(I)<n:continue
   B={}
   for i in sorted(I,key=lambda i:(not bool(J[i][3]),i)):
    x=J[i][2];z=1<<i
    while x:
     j=x.bit_length()-1
     if j not in B:B[j]=x,z;break
     y,v=B[j];x^=y;z^=v
   if len(B)<n:continue
   assert len(B)==n
   assert not any(red(y,{i:x for i,(x,z)in B.items()})for y in Y.values())
   A0=[0]*len(J)
   for i,y in enumerate(YY):
    x=y;c0=0
    while x:
     j=x.bit_length()-1;w,v=B[j];x^=w;c0^=v
    for j in bits(c0):A0[j]|=1<<i
   S=tuple(j for j,v in enumerate(A0)if v)
   assert len(S)==n
   r0=len(basis(J[j][3]for j in S))
   ok.append((r0,L,S,A0))
  if end:break
 for r0,L,S,A0 in sorted(ok,key=lambda x:-x[0])[:a.take]:
  W=[V for i,V in enumerate(T0)if i not in old]
  for j in S:
   u0,v0,_,_=J[j];Z=[0]*3;Z[du]=u0;Z[dv]=v0;Z[ax]=A0[j];W.append(Z)
  R=set()
  for p0 in W:R.symmetric_difference_update(itertools.product(*[list(bits(w))for w in p0]))
  assert R==truth and len(W)==313
  D0=dict(n=O['n'],m=len(W))
  for i,s in enumerate('uvw'):D0[s]=[[int(v0[i]>>j&1)for j in range(D[i])]for v0 in W]
  f=f'FMM-A781-rank-preserving-active-escape-free{ax}-depth{a.depth}-seed{len(out)}.json'
  with open(f,'x')as file:json.dump(D0,file,separators=(',',':'));file.write('\n')
  out.append(dict(path=f,external_grade_rank=r0,active_atoms=n,intersection_flag_dim=(len(F0&L)).bit_length()-1))
 print('component',n,'target',len(Y),'flag dimension',q,'test flags',tests,'exact alternative basis flags',len(ok),'status',end,
       'best external quotient rank',max((x[0]for x in ok),default=0),flush=True)
 if found or end:break
with open(f'FMM-A781-rank-preserving-active-escape-catalogue-free{ax}-depth{a.depth}.json','x')as file:json.dump(dict(axis=ax,tests=tests,alternatives=out),file,indent=2);file.write('\n')
