"""Exact unrestricted GF(2) rank <=13 test for the 14-product active tensor.
Factor on its 11-dimensional mode U; quotient all rank-one V-W dyads by T(U*).
"""
import argparse,collections,itertools,json,time
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=60);a=p.parse_args()
f='FMM-A772-packed-flags-a783-saturated-free1.json'
C=json.load(open(f))['components'][0];I=C['original'];ID=set(I)
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
D=[49,63,63]
def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def xsum(G):
 x=0
 for u in G:x^=u
 return x
def bt(V):return sum(1<<j for j,x in enumerate(V)if x%2)
def insert(x,B):
 while x:
  z=x.bit_length()-1
  if z not in B:B[z]=x;return True
  x^=B[z]
 return False
def basis(V):
 B={}
 for v in V:insert(v,B)
 return B
def red(x,B):
 for k,v in sorted(B.items(),reverse=True):
  if x>>k&1:x^=v
 return x
def compress(V):
 B={};Z=[];J=[]
 for x in V:
  c=0
  while x:
   z=x.bit_length()-1
   if z not in B:
    w=1<<len(B);B[z]=x,w;J.append(x);c^=w;break
   u,v=B[z];x^=u;c^=v
  Z.append(c)
 assert all(xsum(J[j]for j in bits(c))==x for x,c in zip(V,Z))
 return len(B),Z,J
def pair(u,v):
 return sum(v<<(D0[2]*i)for i in bits(u))
T0=list(zip(*(list(map(bt,O[k]))for k in 'uvw')))
D0,W,J=zip(*(compress([T0[i][k]for i in I])for k in range(3)))
d,e,g=D0;assert len(I)==14 and d==11
T=list(zip(*W));Y=[xsum(pair(v,w)for u,v,w in T if u>>i&1)for i in range(d)]
BY=basis(Y);assert len(BY)==d
R=tuple(sorted(BY.items(),reverse=True));G={};Z=[];num=0
def rem(x):
 for k,y in R:
  if x>>k&1:x^=y
 return x
t0=time.monotonic()
for x in range(1,1<<e):
 for y in range(1,1<<g):
  t=pair(x,y);q=rem(t);G.setdefault(q,[]).append(t);num+=1
A0=G[0];BZ=basis(A0)
assert num==((1<<e)-1)*((1<<g)-1) and len(BZ)==7
L=sorted(G);P={};allD=collections.Counter();stats=collections.Counter();first=None
for q in L:
 if not q:continue
 V=G[q]
 if len(V)>1:
  B=basis(red(V[0]^w,BZ)for w in V[1:])
  assert all(not rem(x)for x in B.values())
  if B:P[q]=tuple(B.values())
 allD[len(P.get(q,()))]+=1
print('target dims',D0,'unrestricted rankone',num,'quotient labels',len(G)-1,'zero labels',len(A0),
 'zero span',len(BZ),'productive labels',len(P),'productive rank distribution',sorted(allD.items()),flush=True)
over=d-len(BZ);checked=set();best=0;bestflag=None;complete=True;exact=None
def test(p,q=0):
 global best,bestflag,exact
 S=tuple(sorted(set([p,q,p^q])-{0}))
 if S in checked or exact is not None:return
 checked.add(S)
 B=basis(x for c in S for x in P.get(c,()))
 rr=len(B);stats['internal'+str(rr)]+=1
 if len(S)==3 and all(c in G for c in S):
  B0=red(xsum(G[c][0]for c in S),BZ);assert not rem(B0)
  rr+=insert(B0,B)
  stats['triangle_added'+str(rr-len(basis(x for c in S for x in P.get(c,()))))]+=1
 if rr>best:best=rr;bestflag=S
 if rr<over:return
 exact=S
for p0 in P:test(p0)
for p0,q0 in itertools.combinations(P,2):
 if time.monotonic()-t0>=a.seconds:complete=False;break
 test(p0,q0)
 if exact is not None:break
if exact is None and complete:
 for p0,A0 in P.items():
  if len(A0)<over-1:continue
  for q0 in L:
   if q0 in (0,p0):continue
   if time.monotonic()-t0>=a.seconds:complete=False;break
   test(p0,q0)
   if exact is not None:break
  if not complete or exact is not None:break
print('complete',complete,'tested flags',len(checked),'max added inner rank',best,'require',over,'exact',exact,flush=True)
path=None
if exact is not None:
 # Any rank-one spanning basis of the selected space suffices (rank <= target + grade budget).
 B={};C0=[]
 for c0 in (0,*exact):
  for t in G.get(c0,[]):
   if insert(t,B):C0.append(t)
 assert len(C0)<=13 and all(not red(y,B)for y in Y)
 R0={};A0=[0]*len(C0)
 for i,t in enumerate(C0):
  c=1<<i
  while t:
   j=t.bit_length()-1
   if j not in R0:R0[j]=(t,c);break
   v,w=R0[j];t^=v;c^=w
 for i,t in enumerate(Y):
  c=0
  while t:
   j=t.bit_length()-1;v,w=R0[j];t^=v;c^=w
  for j in bits(c):A0[j]|=1<<i
 L0=[v for i,v in enumerate(T0)if i not in ID]
 for u,t in zip(A0,C0):
  if not u:continue
  K=[(t>>(g*i))&((1<<g)-1)for i in range(e)]
  v=sum(1<<i for i,x in enumerate(K)if x);w=next(x for x in K if x);assert pair(v,w)==t
  L0.append(tuple(xsum(J[k][i]for i in bits(x))for k,x in enumerate([u,v,w])))
 T1=[[0]*D[1]for _ in range(D[0])]
 for u,v,w in L0:
  for i,j in itertools.product(bits(u),bits(v)):T1[i][j]^=w
 assert len(L0)<=312 and all(T1[7*i+k][9*l+j]==((1<<(7*j+i))if k==l else 0)
     for i,k,l,j in itertools.product(range(7),range(7),range(7),range(9)))
 path=f'FMM-A787-full-binary-exact-{len(L0)}.json'
 R1=dict(n=O['n'],m=len(L0),**{s:[[int(t[k]>>i&1)for i in range(D[k])]for t in L0]for k,s in enumerate('uvw')})
 with open(path,'x')as f1:json.dump(R1,f1,separators=(',',':'));f1.write('\n')
print('verified rank witness',path,'stats',dict(stats),flush=True)
with open('FMM-A787-unrestricted-active-14-rank.json','x')as f1:
 json.dump(dict(component=I,dimensions=D0,raw_atoms=num,quotient_labels=len(G)-1,zero_atoms=len(G[0]),zero_rank=len(BZ),
   productive_labels=len(P),distribution=allD,best_inner_addition=best,needed=over,best_flag=bestflag,
   flags=len(checked),stats=stats,complete=complete,positive=path,exact_local_rank=(len(I)if complete and not path else None)),f1,indent=2);f1.write('\n')
