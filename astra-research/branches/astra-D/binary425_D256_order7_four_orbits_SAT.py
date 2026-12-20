"""Remaining binary physical order-7 symmetry: four 7-orbits and four singletons."""
from binary425_D243_order4_pure_orbit_SAT import CNF,replay
from binary425_D240_order4_invariant_linear_obstruction import bits,app,compose,cols_id,add,transpose,invariants,algebra,rem,pure,T,DS,kron_ab
from itertools import product
from pathlib import Path
import sys,subprocess,json
def power(X,n):
 R=cols_id(len(X))
 for k in range(n):R=compose(X,R)
 return R
def action(case):
 P=[2,4,3,8]
 R=[2,4,(3 if not case else 5),8,16]
 Q=[1,2]
 assert power(P,7)==cols_id(4)and power(R,7)==cols_id(5)
 G=(kron_ab(transpose(power(Q,6),2),P),
    kron_ab(transpose(power(R,6),5),Q),
    kron_ab(transpose(power(P,6),4),R))
 P0=[[power(X,k)for X in G]for k in range(7)]
 K=[invariants(add(X,cols_id(n)))for X,n in zip(G,DS)]
 Z=0
 for i,j,k in product(range(4),range(5),range(2)):Z^=pure(G[0][2*i+k],G[1][5*k+j],G[2][4*j+i])
 assert Z==T
 def norms():
  for i,j,k in product(*[range(n)for n in DS]):
   y=0
   for X,Y,Z in P0:y^=pure(X[i],Y[j],Z[k])
   yield y
 E=algebra(norms())[0];print('image ranks',len(E),'fixed factors',list(map(len,K)),flush=True)
 assert rem(T,E)
 return G,P0,K,sorted(E)
def main(case,limit):
 G,G0,K,CHK=action(case);X=CNF()
 seed=[[[X.fresh()for _ in range(n)]for n in DS]for _ in range(4)]
 S=[];fseed=[]
 for i in range(4):
  tmp=[[X.fresh()for _ in a]for a in K];fseed.append(tmp)
  for s in tmp:X.add(*s)
  S.append([[X.sum([tmp[h][j]for j,w in enumerate(K[h])if w>>u&1])for u in range(n)]for h,n in enumerate(DS)])
 H=[]
 for a in seed:
  for s in a:X.add(*s)
  O=[[[X.sum([a[h][j]for j in bits(u)])for u in transpose(G0[k][h],DS[h])]for h in range(3)]for k in range(7)]
  X.add(*[X.sum((x,y))for h in range(3)for x,y in zip(O[0][h],O[1][h])if x!=y])
  # In each of the 4 long orbits, the input B restricted to the two
  # physically fixed columns supplies an independent B coefficient in
  # the rank-tight equivariant (1,2,2) comparison. It is constant along
  # the orbit and therefore free to use as an ordering key.
  for k in range(1,7):X.le(O[0][0],O[k][0])
  H.append(O)
 Bf=[[orb[0][1][i]for i in [3,4,8,9]] for orb in H]
 for m in range(1,16):X.add(*[X.sum([Bf[k][j]for k in bits(m)])for j in range(4)])
 for t in range(1,4):X.le(Bf[t-1],Bf[t])
 for t in range(1,4):X.le(S[t-1][0],S[t][0])
 for q in CHK:
  i,r=divmod(q,200);j,k=divmod(r,20)
  W=[X.and_(a[i],b[j],c[k])for T0 in H for a,b,c in T0]+[X.and_(a[i],b[j],c[k])for a,b,c in S]
  X.xor_(W,(T>>q)&1)
 p=Path(f'binary425-D256-order7-case{case}.xcnf');X.write(p)
 print('built',p,X.N,len(X.cnf),len(X.xor),len(CHK),flush=True)
 with p.with_suffix('.solver.log').open('w')as f:
  r=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(limit),str(p)],stdout=f,stderr=f)
 print('STATUS',case,r.returncode,flush=True)
 if r.returncode==10:
  log=p.with_suffix('.solver.log').read_text();pos={int(y)for l in log.splitlines()if l.startswith('v ')for y in l[2:].split()if int(y)>0}
  O=[]
  for Z in seed:
   w=[sum(1<<i for i,j in enumerate(a)if j in pos)for a in Z]
   for _ in range(7):O.append(w);w=[app(S,v)for S,v in zip(G,w)]
  for Z in fseed:O.append([app(X,sum(1<<i for i,j in enumerate(a)if j in pos))for X,a in zip(K,Z)])
  assert replay(O)and len(O)==32
  p.with_suffix('.EXACT.json').write_text(json.dumps(dict(shape=[4,2,5],terms=O,G=G))+'\n')
  print('EXACT',len(O),flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
