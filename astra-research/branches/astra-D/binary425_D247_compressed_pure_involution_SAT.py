"""Smaller necessary pure involution ansatz (D246). All validation is exact."""
from binary425_D243_order4_pure_orbit_SAT import CNF
from itertools import product
from pathlib import Path
import sys, subprocess,json

def bits(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def app(X,x):return sum(1<<X[i]for i in bits(x))
def act_case(c,inner):
 I=(1,0)if inner else(0,1)
 if c==0:C=(1,0,2)
 if c==1:C=(1,0,3,2)
 if c==2:C=(1,0,2,3)
 n=len(C);P=(1,0)
 G=([2*P[i]+I[j]for i,j in product(range(2),repeat=2)],
    [n*I[i]+C[j]for i,j in product(range(2),range(n))],
    [2*C[i]+P[j]for i,j in product(range(n),range(2))])
 D=4,2*n,2*n
 q=lambda a,b,c:(D[1]*a+b)*D[2]+c
 target=set(q(2*i+k,n*k+j,2*j+i)for i,j,k in product(range(2),range(n),range(2)))
 assert {q(G[0][2*i+k],G[1][n*k+j],G[2][2*j+i])for i,j,k in product(range(2),range(n),range(2))}==target
 checks=[];odd=[]
 for u in product(*[range(d)for d in D]):
  a=q(*u);b=q(*[G[i][u[i]]for i in range(3)])
  if a==b and a in target:odd.append(u)
  if a<b:checks.append((u,int(a in target)))
 return n,D,G,target,odd,checks
def replay(n,D,S,target):
 Z=set()
 for a,b,c in S:
  for i,j,k in product(bits(a),bits(b),bits(c)):
   q=(D[1]*i+j)*D[2]+k
   if q in Z:Z.remove(q)
   else:Z.add(q)
 return Z==target
def setup(case,inner,screen,R,tag):
 n,D,G,target,odd,checks=act_case(case,inner)
 if odd:raise RuntimeError(('transfer obstruction',odd))
 F=CNF();seed=[[[F.fresh()for _ in range(d)]for d in D]for _ in range(R)]
 V=[]
 for slot in seed:
  orb=[slot,[[slot[i][j]for j in G[i]]for i in range(3)]]
  # At most R nonzero pairs. D246 rules out a solution with fewer pairs
  # at these shapes (14>12 or 11>10), so requiring them nonzero is safe.
  for a in range(3):F.add(*slot[a])
  ds=[F.sum((x,y))for a in range(3)for x,y in zip(orb[0][a],orb[1][a])if x!=y]
  F.add(*ds)
  F.le(orb[0][0],orb[1][0]);V.append(orb)
 for k in range(1,R):F.le(V[k-1][0][0],V[k][0][0])
 for (i,j,k),rhs in checks:
  F.xor_([F.and_(a[i],b[j],c[k])for orb in V for a,b,c in orb],rhs)
 if screen:
  for axis in range(2):
   seen=set()
   for u in range(1,1<<D[axis]):
    if u in seen:continue
    seen.update([u,app(G[axis],u)])
    if axis==1 and u.bit_count()>2:continue
    if axis==0:
     v=u&3;w=u>>2;r=1 if not v or not w or v==w else 2
     lb=r*n
    else:
     v=u&((1<<n)-1);w=u>>n;r=1 if not v or not w or v==w else 2
     lb=2*r
    F.atleast([F.sum([orb[k][axis][j]for j in bits(u)])for orb in V for k in range(2)],lb)
 f=Path(tag+'.xcnf');F.write(f)
 ctrl=dict(seed=seed,shape=[2,2,n],count=R,coord_check=len(checks),dimensions=D,variables=F.N,clauses=len(F.cnf),xor=len(F.xor))
 Path(tag+'-recipe.json').write_text(json.dumps(ctrl,indent=2)+'\n')
 print('built',f,F.N,len(F.cnf),len(F.xor),len(checks),flush=True)
 return f,G,seed,n,D,target

if __name__=='__main__':
 I=int(sys.argv[1]);J=int(sys.argv[2]);lim=int(sys.argv[3]);screen=int(sys.argv[4])
 R=6 if I==0 else 7
 tag=f'binary425-D247-compressed-case{I}-inner{J}-screen{screen}'
 f,G,seed,n,D,target=setup(I,J,screen,R,tag)
 solver='../astra-F/sat-local/cms/build/cryptominisat5'
 with Path(tag+'.solver.log').open('w')as w:
  res=subprocess.run([solver,'--verb','0','--threads','1','--maxtime',str(lim),str(f)],stdout=w,stderr=w)
 print('STATUS',I,J,screen,R,res.returncode,flush=True)
 if res.returncode==10:
  log=Path(tag+'.solver.log').read_text()
  pos={int(y)for l in log.splitlines()if l.startswith('v ')for y in l[2:].split()if int(y)>0}
  O=[]
  for Z in seed:
   w=[sum(1<<i for i,j in enumerate(a)if j in pos)for a in Z]
   O.extend([w,[app(S,v)for S,v in zip(G,w)]])
  assert replay(n,D,O,target)and len(O)==2*R and all(all(x)for x in O)
  Path(tag+'-EXACT.json').write_text(json.dumps(dict(shape=[2,2,n],terms=O,G=G))+'\n')
  print('EXACT',len(O),flush=True)
