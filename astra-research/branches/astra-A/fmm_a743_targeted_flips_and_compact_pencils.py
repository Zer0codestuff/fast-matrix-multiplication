"""Look for a real rank312 by exact flips near the two surviving four-helper shadow families."""
import argparse,collections,itertools,json,time
p=argparse.ArgumentParser();p.add_argument('--states',type=int,default=300);p.add_argument('--seconds',type=int,default=60);a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));D=[49,63,63]
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
def xsum(G):
 x=0
 for u in G:x^=u
 return x
B=[tuple(bt(O[k][i])for k in 'uvw')for i in range(313)]
H1=(21,119,206,274);H2=(39,140,235,239);C0=set(H1+H2+(30,167,169,182))
def pair(u,v,e):return sum(v<<(i*e)for i in bits(u))
def rows(x,d,e):return [(x>>(i*e))&((1<<e)-1)for i in range(d)]
def basis(V,cap=0):
 B={}
 for v in V:
  while v:
   i=v.bit_length()-1
   if i not in B:B[i]=v;break
   v^=B[i]
  if cap and len(B)>cap:return B
 return B
def rank(x,d,e,cap=0):return len(basis(rows(x,d,e),cap))
def cols(R,e):return [mask(i for i,v in enumerate(R)if v>>j&1)for j in range(e)]
def span(V):
 S=[0]
 for x in V:S+=list(x^y for y in S)
 return set(S)-{0}
def split(M,d,e):
 R=rows(M,d,e);A=list(basis(R,2).values())
 if not A:return []
 if len(A)==1:
  u=A[0];return [(mask(j for j,v in enumerate(R)if v),u)]
 assert len(A)==2
 u,v=A;w=u^v;assert set(R)<={0,u,v,w}
 return [(mask(j for j,z in enumerate(R)if z in (u,w)),u),
         (mask(j for j,z in enumerate(R)if z in (v,w)),v)]
def combined(M,N,d,e):
 R=[rank(t,d,e,3)for t in (M,N,M^N)]
 if min(R)==0:
  if R[0]==0 and R[1]<=2:return [(u,v,2)for u,v in split(N,d,e)]
  if R[1]==0 and R[0]<=2:return [(u,v,1)for u,v in split(M,d,e)]
 if min(R)>0 and sum(R)>6:return None
 J=[(M,1),(N,2),(M^N,3)]
 for ((X,a),(Y,b)) in itertools.combinations(J,2):
  rx=rank(X,d,e,2);ry=rank(Y,d,e,2)
  if rx+ry<=3 and max(rx,ry)<=2:
   Z=(induce(X,Y,a,b))
   return [(u,v,Z[0])for u,v in split(X,d,e)]+[(u,v,Z[1])for u,v in split(Y,d,e)]
 if R!=[2,2,2]:return None
 A=rows(M,d,e);B=rows(N,d,e)
 R=span(basis(A).values())&span(basis(B).values())
 C=span(basis(cols(A,e)).values())&span(basis(cols(B,e)).values())
 for u,v in itertools.product(C,R):
  T=pair(u,v,e);X=M^T;Y=N^T
  if rank(X,d,e,1)==rank(Y,d,e,1)==1:
   u0,v0=split(X,d,e)[0];u1,v1=split(Y,d,e)[0];return [(u0,v0,1),(u1,v1,2),(u,v,3)]
 return None
def induce(X,Y,a,b):
 # If X=lambda_a(T),Y=lambda_b(T), find the two corresponding dual output vectors.
 def par(x):return x.bit_count()%2
 c=next(i for i in [1,2,3]if par(i&a)and not par(i&b));d=next(i for i in [1,2,3]if par(i&b)and not par(i&a))
 assert c!=d;return c,d
def flips(T,attention):
 C=[collections.defaultdict(list)for _ in range(3)]
 for i,t in enumerate(T):
  for j,x in enumerate(t):C[j][x].append(i)
 for j in range(3):
  b,c=[i for i in range(3)if i!=j]
  for K in C[j].values():
   for i,l in itertools.combinations(K,2):
    if i not in attention and l not in attention:continue
    for q in (0,1):
     v=list(T[i]);w=list(T[l])
     if q:b,c=c,b
     v[b]^=w[b];w[c]^=v[c]
     F=T.copy();F[i]=tuple(v);F[l]=tuple(w)
     yield (j,i,l,q),F
     if q:b,c=c,b
def verify(S):
 X=set()
 for T0 in S:X.symmetric_difference_update(itertools.product(*[list(bits(i))for i in T0]))
 return X=={(7*i+k,9*k+j,7*j+i)for i,k,j in itertools.product(range(7),range(7),range(9))}
start=time.monotonic();seen=set();stats=collections.Counter();shortlist=[]
QUEUE=[(('base',),B)]+list(flips(B,C0))
for desc,T in QUEUE:
 if len(seen)>=a.states or time.monotonic()-start>a.seconds:break
 W=tuple(sorted(T))
 if W in seen:continue
 seen.add(W)
 if not all(all(x)for x in T):
  paid=[x for x in T if all(x)]
  if len(paid)<313:
   assert verify(paid);print('FOUND degenerate',desc,len(paid),flush=True);break
 changed=set(desc[1:3])if desc[0]!='base' else set()
 for ax in range(3):
  k,l=[j for j in range(3)if j!=ax];d,e=D[k],D[l]
  p0=[pair(T[i][k],T[i][l],e)for i in range(313)]
  C=set(H1+H2)|changed
  # Each pencil has at least three indices from one of the highly coupled original packets.
  HH={H1,H2}
  for H in (H1,H2):
   for j in changed:
    for K in itertools.combinations(H,3):HH.add(tuple(sorted((*K,j))))
  for h in sorted(HH):
   if len(set(h))!=4:continue
   zz=sorted(set(T[i][ax]for i in h))
   if len(zz)<2 or len(basis(zz))!=2:continue
   er=[0,zz[0],zz[1],zz[0]^zz[1]]
   pat=[er.index(T[i][ax])for i in h]
   mm=[xsum(p0[i]for i,z in zip(h,pat)if z>>j&1)for j in range(2)]
   pool=[i for i in sorted(C0|changed)if i not in h]
   V=[[(0,-1)],[(0,-1)]]
   for i in pool:
    for j in range(2):
     x=mm[j]^p0[i]
     if rank(x,d,e,3)<=3:V[j].append((p0[i],i))
   stats['families']+=1
   for (x,i),(y,j) in itertools.product(*V):
    M,N=mm[0]^x,mm[1]^y
    # Prefer physically compact candidates for later full affine enumeration, even without a shared tail.
    Q=[rank(t,d,e,3)for t in (M,N,M^N)]
    if Q==[2,2,2] and len(shortlist)<50:shortlist.append(dict(flip=desc,axis=ax,helpers=h,adjustments=[i,j]))
    G=combined(M,N,d,e)
    if G is None:continue
    S=[]
    for h0,v in enumerate(T):
     if h0 in h:continue
     W0=list(v)
     if h0==i:W0[ax]^=er[1]
     if h0==j:W0[ax]^=er[2]
     if all(W0):S.append(W0)
    for u,v,z in G:
     W0=[0]*3;W0[k]=u;W0[l]=v;W0[ax]=er[z]
     if all(W0):S.append(W0)
    assert len(S)<=312 and verify(S),(desc,ax,h,i,j)
    out=dict(n=O['n'],m=len(S))
    for j,k0 in enumerate('uvw'):out[k0]=[[int(v[j]>>i&1)for i in range(D[j])]for v in S]
    with open(f'FMM-A743-prospective-F2-exact{len(S)}.json','x')as file:json.dump(out,file,separators=(',',':'));file.write('\n')
    print('FOUND',desc,ax,h,i,j,len(S),flush=True)
    raise SystemExit
print('states',len(seen),'queue',len(QUEUE),'families',stats['families'],'shortlist',len(shortlist),'not a complete rank search',flush=True)
with open('FMM-A743-targeted-flips-and-compact-pencils.json','x')as file:json.dump(dict(states=len(seen),queue=len(QUEUE),families=stats['families'],shortlist=shortlist),file,indent=2);file.write('\n')
