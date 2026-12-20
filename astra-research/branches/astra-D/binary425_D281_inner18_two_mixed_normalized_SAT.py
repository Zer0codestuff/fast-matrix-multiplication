"""Equivalent SAT ansatz for (x,y,z,w)=(22,0,2,8), D=11."""
from binary425_D243_order4_pure_orbit_SAT import CNF,replay
from binary425_D240_order4_invariant_linear_obstruction import bits,algebra
from binary425_D266_inner_extremal_444_SAT import solver_space,dy
from itertools import product
from pathlib import Path
import json,sys,subprocess
def classes():
 return [(a,b,11-a-b)for a in (2,3)for b in range(a,(11-a)//2+1)]
def run(ci,kind,lim):
 sz=classes()[ci];X=CNF()
 V=lambda k:[X.fresh()for _ in range(k)]
 dot=lambda a,b:[X.and_(x,y)for x,y in product(a,b)]
 def rank2(n):
  a,b=V(n),V(n);X.add(*a);X.add(*b);X.add(*[X.sum((x,y))for x,y in zip(a,b)]);return a,b
 def rank1(n):
  a,p=V(n),V(2);X.add(*a);X.add(*p)
  return [X.and_(x,p[0])for x in a],[X.and_(x,p[1])for x in a]
 def pair(k):
  a,u=(rank1 if k==1 else rank2)(4);v,b=(rank1 if k==2 else rank2)(5)
  return (a,u,v,b)
 L=[];C=[]
 for r in sz:
  T=[]
  for j in range(r):
   a,b=V(4),V(5);X.add(*a);X.add(*b);T.append((a,b))
  for j in range(1,r):X.le(T[j-1][0]+T[j-1][1],T[j][0]+T[j][1])
  L.append(T);C.append([dot(a,b)for a,b in T])
 H=[pair(j)for j in ([(1,1),(1,2),(2,2)][kind])]+[pair(0)for _ in range(8)]
 def mag(e):
  a,u,v,b=e
  ap=[X.sum((x,y))for x,y in zip(a,u)];bp=[X.sum((x,y))for x,y in zip(b,v)]
  return [dot(a,b),dot(u,v),dot(ap,bp)],dot(a,v)
 G,D=mag(H[0]);Z=[];prev=None;flags=[]
 a,u,v,b=H[0]
 ga=[a,u,[X.sum((x,y))for x,y in zip(a,u)]]
 gb=[b,v,[X.sum((x,y))for x,y in zip(b,v)]]
 for c,d in enumerate(sz):
  if d!=2:continue
  for k in (0,1):
   O=[L[c][0][k],L[c][1][k],(ga if k==0 else gb)[c]]
   for z in range(1,8):X.add(*[X.sum([O[j][i]for j in bits(z)])for i in range(len(O[0]))])
   if c==0:
    for j,w in enumerate(O):
     for i,b0 in enumerate(w):X.add(b0 if i==j else -b0)
 for t,H0 in enumerate(H[1:]):
  O,W=mag(H0);lam=X.one if t==0 else X.fresh()
  if t:flags.append(lam)
  for h,r in enumerate(sz):
   eta=V(r)
   if r==2:
    X.add(-lam,-eta[0]);X.add(-lam,-eta[1])
    X.add(lam,eta[0],eta[1]);X.add(-eta[0],-eta[1])
   for i in range(20):X.xor_([O[h][i],X.and_(lam,G[h][i])]+[X.and_(eta[j],C[h][j][i])for j in range(r)],0)
  Z.append([X.sum((W[i],X.and_(lam,D[i])))for i in range(20)])
  if t:
   cur=H0[0]+H0[1]+H0[2]+H0[3]
   if prev is not None:X.le(prev,cur)
   prev=cur
 if 2 in sz:X.atleast(flags,2);X.atleast([-v for v in flags],5)
 C0=[x for c in C for x in c]+Z;assert len(C0)==20
 for i in range(20):
  q=V(20)
  for j,p in enumerate(C0):X.xor_([X.and_(a,b)for a,b in zip(p,q)],int(i==j))
 p=Path(f'binary425-D281-inner18-two-mixed-palette{ci:02}-kind{kind}.xcnf');X.write(p)
 print('built',p,'dims',sz,X.N,len(X.cnf),len(X.xor),flush=True)
 with p.with_suffix('.solver.log').open('w')as f:
  r=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(lim),str(p)],stdout=f,stderr=f)
 print('STATUS',ci,kind,r.returncode,flush=True)
 if r.returncode==10:
  log=p.with_suffix('.solver.log').read_text();pos={int(y)for l in log.splitlines()if l.startswith('v ')for y in l[2:].split()if int(y)>0}
  def word(l):return sum(1<<i for i,v in enumerate(l)if (v>0)==(abs(v) in pos))
  def expand_A(a,p):return sum(p<<(2*i)for i in bits(a))
  def expand_B(b,q):return sum(b<<(5*i)for i in bits(q))
  P=[]
  for h,S in enumerate(L):
   proj=[3,5,1][h]
   for A,B in S:
    a,b=word(A),word(B)
    for M in (proj,proj^9):
     p0,q0=next((x,y)for x,y in product(range(1,4),repeat=2)if dy(x,y,2)==M)
     P.append((expand_A(a,p0),expand_B(b,q0)))
  for A,U,V0,B in H:
   a,u,v,b=map(word,(A,U,V0,B))
   P.append((expand_A(a,1)^expand_A(u,2),expand_B(v,1)^expand_B(b,2)))
  WW=[dy(a,b,10)for a,b in P]
  Z=[sum(1<<((2*i+k)*10+(5*k+j))for k in range(2))for j,i in product(range(5),range(4))]
  W=solver_space(WW,Z)
  O=[(a,b,sum(1<<j for j,x in enumerate(W)if x>>i&1))for i,(a,b)in enumerate(P)]
  assert replay(O)and len(O)==32 and all(all(t)for t in O)
  p.with_suffix('.EXACT.json').write_text(json.dumps(dict(shape=[4,2,5],terms=O,palette=sz,kind=kind))+'\n')
  print('EXACT',len(O),flush=True)
 return r.returncode
if __name__=='__main__':
 lo,hi,lim=map(int,sys.argv[1:]);print('classes',classes(),flush=True)
 for i in range(lo,min(hi,len(classes()))):
  for j in range(3):
   if run(i,j,lim)==10:sys.exit(0)
