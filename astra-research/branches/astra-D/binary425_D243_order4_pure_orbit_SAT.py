"""Exact C4 rank-32 ansatz over F2; no numeric or characteristic-zero reduction."""
from binary425_D240_order4_invariant_linear_obstruction import *
from pathlib import Path
import sys, subprocess

def cycle_chart(P):
 n=sum(P)
 if 3 in P:return jordan(P)
 G=[];a=0
 for k in P:G.extend(1<<(a+(i+1)%k)for i in range(k));a+=k
 assert len(G)==n
 return G
def M(v,G):return [app(G,x)for x in v]
def actionP(L):
 G=axes(*[cycle_chart(a)for a in L]);S=[compose(X,X)for X in G];C=[compose(X,Y)for X,Y in zip(G,S)]
 t=0
 for i,j,k in product(range(4),range(5),range(2)):t^=pure(G[0][2*i+k],G[1][5*k+j],G[2][4*j+i])
 assert t==T
 rank1=[]
 for i,j,k in product(*[range(d)for d in DS]):
  trace=pure(1<<i,1<<j,1<<k)^pure(G[0][i],G[1][j],G[2][k])^pure(S[0][i],S[1][j],S[2][k])^pure(C[0][i],C[1][j],C[2][k])
  rank1.append(trace)
 Q=algebra(rank1)[0];assert rem(T,Q)
 return G,sorted(Q),[list(map(lambda X:transpose(X,DS[g]),(cols_id(DS[g]),G[g],S[g],C[g])))for g in range(3)]

class CNF:
 def __init__(self):
  self.N=0;self.cnf=[];self.xor=[];self.gates={}
  self.zero=self.fresh();self.add(-self.zero)
  self.one=-self.zero
 def fresh(self):self.N+=1;return self.N
 def add(self,*l):self.cnf.append(l)
 def xor_(self,L,r):
  # XOR of literals equals r
  r^=sum(x<0 for x in L)%2
  R=set()
  for x in L:
   y=abs(x)
   if y in R:R.remove(y)
   else:R.add(y)
  if not R:
   if r:self.add()
   return
  L=list(sorted(R));self.xor.append(tuple(L if r else [-L[0]]+L[1:]))
 def sum(self,L):
  L=tuple(sorted(L))
  if not L:return self.zero
  if len(L)==1:return L[0]
  K=('xor',L)
  if K not in self.gates:
   w=self.fresh();self.xor_(L+(w,),0);self.gates[K]=w
  return self.gates[K]
 def and_(self,*L):
  if self.zero in L:return self.zero
  S=set(x for x in L if x!=self.one)
  if any(-x in S for x in S):return self.zero
  if not S:return self.one
  if len(S)==1:return next(iter(S))
  L=tuple(sorted(S));K=('and',L)
  if K not in self.gates:
   w=self.fresh()
   for l in L:self.add(-w,l)
   self.add(w,*[-x for x in L]);self.gates[K]=w
  return self.gates[K]
 def or_(self,*L):return -self.and_(*[-x for x in L])
 def le(self,a,b):
  p=self.one
  for x,y in reversed(list(zip(a,b))):
   if x==y:continue
   self.add(-p,-x,y)
   p=self.and_(p,-self.sum((x,y)))
 def atleast(self,L,h):
  q=[self.one]+[self.zero]*h
  for i,x in enumerate(L):
   Q=[self.one]+[self.or_(q[j],self.and_(q[j-1],x))for j in range(1,min(i+1,h)+1)]
   q=Q+[self.zero]*(h+1-len(Q))
  self.add(q[h])
 def write(self,p):
  with p.open('w')as f:
   print('p cnf',self.N,len(self.cnf)+len(self.xor),file=f)
   for L in self.cnf:print(*L,0,file=f)
   for L in self.xor:print('x'+str(L[0]),*L[1:],0,file=f)

def target_A_rank(a):
 X=[(a>>(2*i))&3 for i in range(4)]
 return 5*len(algebra(X)[0])
def target_B_rank(b):
 return 4*len(algebra([b&31,b>>5])[0])
def encode(L,R,screen,tag):
 G,check,Gt=actionP(L)
 F=CNF();seed=[[[F.fresh()for _ in range(d)]for d in DS]for _ in range(R)]
 V=[]
 for slot in seed:
  for a in range(3):F.add(*slot[a])
  orb=[[[F.sum([slot[a][j]for j in bits(z)])for z in Gt[a][k]]for a in range(3)]for k in range(4)]
  # Correct orbit length and choice of least A factor in own orbit.
  F.add(*[F.sum((x,y))for a in range(3)for x,y in zip(orb[0][a],orb[2][a])if x!=y])
  for k in range(1,4):F.le(orb[0][0],orb[k][0])
  V.append(orb)
 for k in range(1,R):F.le(V[k-1][0][0],V[k][0][0])
 for q in check:
  i,r=divmod(q,10*20);j,k=divmod(r,20)
  W=[F.and_(a[i],b[j],c[k])for orb in V for a,b,c in orb]
  F.xor_(W,(T>>q)&1)
 if screen:
  for ax in range(min(screen,2)):
   a=DS[ax];H=transpose(G[ax],a);seen=set()
   for u in range(1,1<<a):
    if u in seen:continue
    V0=u
    for _ in range(4):seen.add(V0);V0=app(H,V0)
    if ax==1 and u.bit_count()>2:continue
    vals=[F.sum([orb[k][ax][j]for j in bits(u)])for orb in V for k in range(4)]
    F.atleast(vals,(target_A_rank if ax==0 else target_B_rank)(u))
 f=Path(tag+'.xcnf');F.write(f)
 ctrl=dict(seed=seed,shape=L,count=R,coord_check=check,dimensions=DS,variables=F.N,clauses=len(F.cnf),xor=len(F.xor))
 Path(tag+'-recipe.json').write_text(json.dumps(ctrl,indent=2)+'\n')
 print('built',f,F.N,len(F.cnf),len(F.xor),len(check),flush=True)
 return f,G,seed
def replay(term):
 S=0
 for T0 in term:S^=pure(*T0)
 return S==T
if __name__=='__main__':
 I=int(sys.argv[1]);lim=int(sys.argv[2]);screen=int(sys.argv[3]);R=int(sys.argv[4])
 Ls=[[[4],b,c]for b,c in product(([2],[1,1]),([4,1],[3,2],[3,1,1]))]
 L=Ls[I];tag=f'binary425-D243-C4-pure-class{I}-screen{screen}-orbits{R}'
 f,G,seed=encode(L,R,screen,tag)
 solver='../astra-F/sat-local/cms/build/cryptominisat5'
 with Path(tag+'.solver.log').open('w')as w:
  res=subprocess.run([solver,'--verb','0','--threads','1','--maxtime',str(lim),str(f)],stdout=w,stderr=w)
 print('STATUS',I,screen,R,res.returncode,flush=True)
 if res.returncode==10:
  log=Path(tag+'.solver.log').read_text()
  pos={int(y)for l in log.splitlines()if l.startswith('v ')for y in l[2:].split()if int(y)>0}
  O=[]
  for Z in seed:
   w=[sum(1<<i for i,j in enumerate(a)if j in pos)for a in Z]
   for _ in range(4):O.append(w);w=[app(S,v)for S,v in zip(G,w)]
  assert replay(O)and len(O)==4*R
  Path(tag+'-EXACT.json').write_text(json.dumps(dict(shape=[4,2,5],terms=O,orbit_partitions=L))+'\n')
  print('EXACT',len(O),flush=True)
