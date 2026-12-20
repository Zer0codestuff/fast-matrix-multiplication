"""Complete (4,4,4) extremal rank-profile ansatz, with full witness recovery."""
from binary425_D243_order4_pure_orbit_SAT import CNF,replay
from binary425_D240_order4_invariant_linear_obstruction import bits,algebra
from itertools import product,permutations
from pathlib import Path
import json,sys,subprocess
def dy(a,b,n):return sum(b<<(n*i)for i in bits(a))
def inc(m):
 if not m:return (1,2,4,8)
 i=m.bit_length()-1
 return tuple((1<<j) if j!=i else m^(1<<i) for j in range(4))
def cases():
 R=[0]+[v for v in range(1,16)if v.bit_count()>1];A=set();P=list(permutations(range(4)))
 for x,y in product(R,repeat=2):
  r=min(tuple(sum(1<<j for j in range(4)if w>>p[j]&1)for w in (x,y))for p in P)
  a,b=map(inc,r)
  if len(algebra(dy(u,v,5)for u,v in zip(a,b))[0])==4:A.add(r)
 return sorted(A)
def solver_space(W,target):
 E={}
 for i,x in enumerate(W):
  u=1<<i
  while x:
   k=x.bit_length()-1
   if k in E:
    z,w=E[k];x^=z;u^=w
   else:E[k]=(x,u);break
 assert len(E)==32
 R=[]
 for x in target:
  u=0
  while x:
   k=x.bit_length()-1;z,w=E[k];x^=z;u^=w
  R.append(u)
 return R
def solve(case,limit,mode):
 ra,rb=cases()[case];a0,b0=inc(ra),inc(rb);L0=[dy(a,b,5)for a,b in zip(a0,b0)]
 O={dy(a,b,5):(a,b)for a in range(1,16)for b in range(1,32)}
 R=[0]
 for x in L0:R+=[x^y for y in R]
 rays=[O[x]for x in R if x in O]
 X=CNF()
 V=lambda k:[X.fresh()for _ in range(k)]
 dot=lambda a,b,c:[X.and_(x,y)for x,y in product(a,b)]
 const=lambda x,n:[X.one if x>>i&1 else X.zero for i in range(n)]
 def one(P):
  X.add(*P)
  for a,b in __import__('itertools').combinations(P,2):X.add(-a,-b)
 L=[list(zip([const(x,4)for x in a0],[const(x,5)for x in b0]))]
 for h in range(2):
  W=[]
  for t in range(4):
   a,b=V(4),V(5);X.add(*a);X.add(*b);W.append((a,b))
  L.append(W)
 for h in (1,2):
  for j in range(1,4):X.le(L[h][j-1][0]+L[h][j-1][1],L[h][j][0]+L[h][j][1])
 C=[dot(a,b,5)for H in L for a,b in H]
 SZ=[];H=[];prev=None
 for t in range(8):
  sel=V(len(rays));one(sel)
  a=[X.or_(*[s for s,(u,v)in zip(sel,rays)if u>>i&1])for i in range(4)]
  b=[X.or_(*[s for s,(u,v)in zip(sel,rays)if v>>i&1])for i in range(5)]
  u,v=V(4),V(5);X.add(*u);X.add(*v)
  ap=[X.sum((x,y))for x,y in zip(a,u)];bp=[X.sum((x,y))for x,y in zip(b,v)]
  X.add(*ap);X.add(*bp)
  x=dot(u,v,5);y=dot(ap,bp,5);z=dot(a,v,5)
  for h,YY in ((1,x),(2,y)):
   zeta=V(4);X.add(*zeta)
   for j in range(20):X.xor_([YY[j]]+[X.and_(zeta[k],C[4*h+k][j])for k in range(4)],0)
  SZ.append(z);H.append((sel,u,v))
  cur=u+v+a+b
  if prev is not None:X.le(prev,cur)
  prev=cur
 if mode>=2:
  S0={0}
  for z0 in L0:S0|={z^z0 for z in S0}
  for m in range(1,1<<len(rays)):
   R=[rays[j]for j in bits(m)]
   A0={0};B0={0}
   for a,b in R:A0|={v^a for v in A0};B0|={v^b for v in B0}
   da=len(A0).bit_length()-1;db=len(B0).bit_length()-1
   na=sum(all(x in A0 for x in [sum(((v>>(5*i+j))&1)<<i for i in range(4))for j in range(5)])for v in S0)
   nb=sum(all(x in B0 for x in [(v>>(5*i))&31 for i in range(4)])for v in S0)
   maxn=min(8,5*da-(na.bit_length()-1),4*db-(nb.bit_length()-1))
   X.atleast([-X.or_(*[q[0][j]for j in bits(m)])for q in H],8-maxn)
  # Within a shared zero-corner tag, selected high partners are
  # independently projected outside its A and B anchor directions.
  for j,(a,b) in enumerate(rays):
   for count in (2,3):
    for S in __import__('itertools').combinations(H,count):
     S0=X.and_(*[q[0][j]for q in S])
     for p,c in ((1,a),(2,b)):
      d=len(S[0][p])
      W=[X.sum([U[p][k]for U in S])for k in range(d)]
      X.add(-S0,*W)
      X.add(-S0,*[(-w if c>>k&1 else w)for k,w in enumerate(W)])
 if mode>=1:
  D=[V(20)for _ in range(20)]
  for i,q in enumerate(D):
   for j,p in enumerate(C+SZ):X.xor_([X.and_(a,b)for a,b in zip(p,q)],int(i==j))
 else:
  D=[V(20)for _ in range(8)]
  for i,q in enumerate(D):
   for j,p in enumerate(C+SZ):X.xor_([X.and_(a,b)for a,b in zip(p,q)],int(12+i==j))
 p=Path(f'binary425-D266-extremal444-case{case:02}-mode{mode}.xcnf');X.write(p)
 print('built',p,'rels',ra,rb,'rays',len(rays),X.N,len(X.cnf),len(X.xor),flush=True)
 with p.with_suffix('.solver.log').open('w')as f:
  r=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(limit),str(p)],stdout=f,stderr=f)
 print('STATUS',case,ra,rb,mode,r.returncode,flush=True)
 if r.returncode==10:
  log=p.with_suffix('.solver.log').read_text();pos={int(y)for l in log.splitlines()if l.startswith('v ')for y in l[2:].split()if int(y)>0}
  def word(l):return sum(1<<i for i,v in enumerate(l)if (v>0)==(abs(v) in pos))
  def expand_A(a,p):return sum(p<<(2*i)for i in bits(a))
  def expand_B(b,q):return sum(b<<(5*i)for i in bits(q))
  LL=[[(word(a),word(b))for a,b in S]for S in L]
  P=[]
  for h,S in enumerate(LL):
   proj=[3,5,1][h]
   for a,b in S:
    for M in (proj,proj^9):
     # M rank one on the 2D inner axis
     p0,q0=next((x,y)for x,y in product(range(1,4),repeat=2)if dy(x,y,2)==M)
     P.append((expand_A(a,p0),expand_B(b,q0)))
  for ts,u,v in H:
   a,b=rays[next(j for j,w in enumerate(ts)if w in pos)]
   P.append((expand_A(a,1)^expand_A(word(u),2),expand_B(word(v),1)^expand_B(b,2)))
  WW=[dy(a,b,10)for a,b in P]
  dims=len(algebra(WW)[0]);print('PAIR DIM',dims,flush=True)
  if dims==32:
   Z=[sum(1<<((2*i+k)*10+(5*k+j))for k in range(2))for j,i in product(range(5),range(4))]
   W=solver_space(WW,Z)
   O=[(a,b,sum(1<<j for j,x in enumerate(W)if x>>i&1))for i,(a,b)in enumerate(P)]
   assert replay(O)and all(all(t)for t in O)
   p.with_suffix('.EXACT.json').write_text(json.dumps(dict(shape=[4,2,5],terms=O,relations=[ra,rb]))+'\n')
   print('EXACT',len(O),flush=True)
  elif mode>=1:raise AssertionError('basis rank')
 return r.returncode
if __name__=='__main__':
 lo,hi,limit,mode=map(int,sys.argv[1:]);print('classes',cases(),flush=True)
 for i in range(lo,min(hi,len(cases()))):
  if solve(i,limit,mode)==10:break
