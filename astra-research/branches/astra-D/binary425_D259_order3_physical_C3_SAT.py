"""Remaining physical order-three binary cases, exact orbit SAT."""
from binary425_D243_order4_pure_orbit_SAT import CNF,replay
from binary425_D240_order4_invariant_linear_obstruction import bits,app,compose,cols_id,add,transpose,invariants,algebra,rem,pure,T,DS,kron_ab
from itertools import product
from pathlib import Path
import sys,subprocess,json
def action(r,q,s):
 def phys(d,t):
  if t==1 and d>=3:return [2,4,1]+[1<<i for i in range(3,d)]
  Z=[u<<(2*j)for j in range(t)for u in (2,3)]+[1<<i for i in range(2*t,d)]
  assert len(Z)==d
  return Z
 P,Q,R=[phys(d,t)for d,t in zip((4,2,5),(r,q,s))]
 G=(kron_ab(transpose(compose(Q,Q),2),P),
    kron_ab(transpose(compose(R,R),5),Q),
    kron_ab(transpose(compose(P,P),4),R))
 S=[compose(X,X)for X in G];assert [compose(X,Y)for X,Y in zip(G,S)]==[cols_id(d)for d in DS]
 K=[invariants(add(X,cols_id(n)))for X,n in zip(G,DS)]
 Z=0
 for i,j,k in product(range(4),range(5),range(2)):Z^=pure(G[0][2*i+k],G[1][5*k+j],G[2][4*j+i])
 assert Z==T
 E=algebra(pure(1<<i,1<<j,1<<k)^pure(G[0][i],G[1][j],G[2][k])^pure(S[0][i],S[1][j],S[2][k])
           for i,j,k in product(*[range(n)for n in DS]))[0]
 assert rem(T,E)
 return G,[[transpose(A,n)for A,n in zip(X,DS)]for X in ([cols_id(n)for n in DS],G,S)],K,sorted(E)
def main(r,q,s,L,limit):
 assert (r,q,s)!=(2,0,1) and (r,q,s)!=(2,0,2)
 G,H,K,CHK=action(r,q,s);X=CNF();n0=32-3*L;assert n0>=0
 seed=[[[X.fresh()for _ in range(n)]for n in DS]for _ in range(L)]
 Z=[];fseed=[]
 for i in range(n0):
  tmp=[[X.fresh()for _ in a]for a in K];fseed.append(tmp)
  for s0 in tmp:X.add(*s0)
  Z.append([[X.sum([tmp[h][j]for j,w in enumerate(K[h])if w>>u&1])for u in range(n)]for h,n in enumerate(DS)])
 O=[]
 for a in seed:
  for s0 in a:X.add(*s0)
  v=[[[X.sum([a[h][j]for j in bits(u)])for u in H[k][h]]for h in range(3)]for k in range(3)]
  X.add(*[X.sum((x,y))for h in range(3)for x,y in zip(v[0][h],v[1][h])if x!=y])
  X.le(v[0][0],v[1][0]);X.le(v[0][0],v[2][0]);O.append(v)
 for t in range(1,L):X.le(O[t-1][0][0],O[t][0][0])
 for t in range(1,n0):X.le(Z[t-1][0],Z[t][0])
 for z in CHK:
  i,r0=divmod(z,200);j,k=divmod(r0,20)
  W=[X.and_(a[i],b[j],c[k])for T0 in O for a,b,c in T0]+[X.and_(a[i],b[j],c[k])for a,b,c in Z]
  X.xor_(W,(T>>z)&1)
 p=Path(f'binary425-D259-order3-r{r}-q{q}-s{s}-orbits{L}.xcnf');X.write(p)
 print('built',p,X.N,len(X.cnf),len(X.xor),len(CHK),flush=True)
 with p.with_suffix('.solver.log').open('w')as f:
  v=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(limit),str(p)],stdout=f,stderr=f)
 print('STATUS',r,q,s,L,v.returncode,flush=True)
 if v.returncode==10:
  log=p.with_suffix('.solver.log').read_text();pos={int(y)for l in log.splitlines()if l.startswith('v ')for y in l[2:].split()if int(y)>0}
  O=[]
  for A in seed:
   w=[sum(1<<i for i,j in enumerate(a)if j in pos)for a in A]
   for _ in range(3):O.append(w);w=[app(S,v)for S,v in zip(G,w)]
  for A in fseed:O.append([app(X,sum(1<<i for i,j in enumerate(a)if j in pos))for X,a in zip(K,A)])
  assert replay(O)and len(O)==32
  p.with_suffix('.EXACT.json').write_text(json.dumps(dict(shape=[4,2,5],terms=O,G=G))+'\n')
  print('EXACT',len(O),flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
