"""Small exact search for rank18 residual MM with optional physical involution symmetry."""
from binary425_D109_single_axis_tangent import D,bits,triple,calc,target
from pathlib import Path
import itertools,json,subprocess,argparse,time

def perm_map(P,Q,R):
 return [[P[i]*2+Q[j]for i in range(4)for j in range(2)],
         [Q[j]*5+R[k]for j in range(2)for k in range(5)],
         [R[k]*4+P[i]for k in range(5)for i in range(4)]]
def act(T,M):
 return tuple(sum(1<<p[j]for j in bits(z)) for p,z in zip(M,T))
class SAT:
 def __init__(self):
  self.v=0;self.cnf=[];self.xor=[];self.cache={}
 def var(self):
  self.v+=1;return self.v
 def prod(self,x,y):
  p=(x,y)if x<y else(y,x)
  u=self.cache.get(p)
  if u:return u
  u=self.var();self.cache[p]=u
  self.cnf.extend([[-u,x],[-u,y],[u,-x,-y]])
  return u
 def equal(self,x,y):
  if x==y:return
  self.cnf.extend([[-x,y],[x,-y]])
 def eqvar(self,x,y):
  v=self.var();self.xor.append(([v,x,y],1));return v
 def lexico(self,A,B):
  assert len(A)==len(B)
  prev=None
  for x,y in reversed(list(zip(A,B))):
   if x==y:continue
   self.cnf.append(([ -prev ] if prev else [])+[-x,y])
   v=self.eqvar(x,y)
   prev=v if prev is None else self.prod(prev,v)
 def write(self,path):
  with path.open('w')as f:
   print('p cnf',self.v,len(self.cnf)+len(self.xor),file=f)
   for c in self.cnf:print(*c,0,file=f)
   for c,b in self.xor:
    assert c
    print('x'+str(c[0] if b else -c[0]),*c[1:],0,file=f)

def run(a):
 Z=json.loads(Path('binary425-D126-involution-scout-results.json').read_bytes())['max_pins_by_type'][a.type]
 T=[tuple(t)for t in Z['terms']]
 M=perm_map(Z['row'],Z['inner'],Z['column']);assert sorted(M[0])==list(range(8))
 pin=[]
 for t in Z['pairs'][:a.pin]:
    u=tuple(t);v=act(t,M);assert u!=v;pin.extend([u,v])
 assert len(pin)==2*a.pin
 h=target^calc(pin)
 assert calc([act(t,M)for t in T])==target
 R=a.rank-len(pin);assert R>0;assert (R-a.fixed)%2==0
 m=(R-a.fixed)//2
 F=SAT()
 V=[[[F.var()for j in range(d)]for d in D]for i in range(m+a.fixed)]
 W=[a0 for a0 in V[:m]]+[[[x[j]for j in P]for x,P in zip(U,M)]for U in V[:m]]+V[m:]
 for i,U in enumerate(V):
  for axis,v in enumerate(U):
   F.cnf.append(v)
   if i>=m:
    for j,k in enumerate(M[axis]):
     if j<k:F.equal(v[j],v[k])
  if i<m:
   F.lexico(U[0],[U[0][j]for j in M[0]])
   delta=[]
   for P,v in zip(M,U):
    for j,k in enumerate(P):
      if j<k:
       z=F.var();F.xor.append(([z,v[j],v[k]],0));delta.append(z)
   F.cnf.append(delta)
 for i in range(1,m):F.lexico(V[i-1][0],V[i][0])
 for i in range(m+1,len(V)):F.lexico(V[i-1][0],V[i][0])
 if a.palette:
  Q=set(t[0]for t in T if t not in pin)
  Q|={act(t,M)[0]for t in T if t not in pin}
  if a.palette>=2:Q|={x^y for x,y in itertools.combinations(sorted(Q),2)}
  Q-= {0}
  for U in V:
   X=U[0]
   for j in range(1,256):
    if j not in Q:F.cnf.append([(-x if j>>i&1 else x)for i,x in enumerate(X)])
 eq=0
 for i,j,k in itertools.product(range(D[0]),range(D[1]),range(D[2])):
  q=(i*D[1]+j)*D[2]+k
  u,v,w=M[0][i],M[1][j],M[2][k]
  z=(u*D[1]+v)*D[2]+w
  b=h>>q&1;assert h>>z&1==b
  if z<q:continue
  C=set()
  for U,V0,W0 in W:
   x=F.prod(F.prod(U[i],V0[j]),W0[k]);C.symmetric_difference_update([x])
  if not C:
   if b: raise RuntimeError('fixed target coefficient cannot be achieved')
  else:F.xor.append((sorted(C),b));eq+=1
 path=a.output.with_suffix('.xcnf');log=a.output.with_suffix('.solver.log');F.write(path)
 info={'shape':[4,2,5],'pinned_pairs':a.pin,'fixed_terms':a.fixed,'orbital_pairs':m,'rank_target':a.rank,'equations':eq,'cnf_vars':F.v,'cnf_constraints':len(F.cnf),'xor_constraints':len(F.xor),'physical_involution':M,'source_state':Z['state'],'palette':len(Q)if a.palette else None}
 print(info,flush=True)
 with log.open('w')as f:
  try:r=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(a.limit),'--random',str(a.seed),str(path)],stdout=f,stderr=f,timeout=a.limit+5).returncode
  except subprocess.TimeoutExpired:r=0
 info['status']=r
 if r==10:
  model={int(x)for l in log.read_text().splitlines()if l.startswith('v ')for x in l[2:].split()if int(x)>0}
  Y=pin+[tuple(sum(1<<j for j,x in enumerate(v)if x in model)for v in U)for U in W]
  assert calc(Y)==target and all(all(t)for t in Y)
  info['terms']=Y;info['rank']=len(Y)
  print('EXACT RANK',len(Y),flush=True)
 else:print('completion status',r,flush=True)
 a.output.write_text(json.dumps(info,indent=2)+'\n')
if __name__=='__main__':
 P=argparse.ArgumentParser();P.add_argument('output',type=Path);P.add_argument('--type',default='4-2-4');P.add_argument('--pin',type=int,default=7);P.add_argument('--rank',type=int,default=32);P.add_argument('--fixed',type=int,default=0);P.add_argument('--seed',type=int,default=425);P.add_argument('--palette',type=int,default=0);P.add_argument('--limit',type=float,default=120);run(P.parse_args())
