"""Rank-tight F8 fixed-column slice pins the four 7-orbit compact dyads."""
from binary425_D256_order7_four_orbits_SAT import action
from binary425_D243_order4_pure_orbit_SAT import CNF,replay
from binary425_D240_order4_invariant_linear_obstruction import bits,app,transpose,algebra,T,DS
from itertools import product,combinations,permutations
from pathlib import Path
import json,sys,subprocess
def dy(a,b):return sum(b<<(2*i)for i in bits(a))
def census():
 C=list(product(range(1,4),repeat=2));G=list(permutations((1,2,3),2))
 A={q for q in combinations(C,4)if len(algebra(dy(a,b)for a,b in q)[0])==4};original=len(A)
 B=[]
 while A:
  q=min(A);orb={tuple(sorted((app(g,a),app(h,b))for a,b in q))for g,h in product(G,repeat=2)}
  assert q in orb and orb<=A;A-=orb
  d={0:0}
  for k,(a,b) in enumerate(q):d.update({v^dy(a,b):m^(1<<k)for v,m in list(d.items())})
  c=[0]*4
  for i in range(4):
   for j in bits(d[1<<i]):c[j]|=1<<i
  B.append(dict(basis=[(a,b,c0)for (a,b),c0 in zip(q,c)],size=len(orb)))
 assert sum(x['size']for x in B)==original;return original,B
def case_encode(case,ix,o,limit):
 G,G0,K,CHK=action(case);X=CNF()
 # A moved-row coefficient chosen as e_0 for first inner coordinate.
 # Its unique F8-dual W multiplier yielding the orbit identity is direct.
 vals=[]
 for v in range(1,8):
  q=0
  for Y in G0:
   a=app(Y[0],1);w=app(Y[2],v<<12)
   for i,j in product(bits(a),bits(w)):q^=1<<(20*i+j)
  m=sum(1<<(20*(2*i)+12+i)for i in range(3))
  if q==m:vals.append(v)
 assert len(vals)==1,v
 v=vals[0]
 seed=[[[X.fresh()for _ in range(n)]for n in DS]for _ in range(4)]
 S=[];fseed=[]
 for i in range(4):
  tmp=[[X.fresh()for _ in a]for a in K];fseed.append(tmp)
  for s in tmp:X.add(*s)
  S.append([[X.sum([tmp[h][j]for j,w in enumerate(K[h])if w>>u&1])for u in range(n)]for h,n in enumerate(DS)])
 H=[]
 for a,(av,wv,bv) in zip(seed,o['basis']):
  for s in a:X.add(*s)
  for i,k in product(range(3),range(2)):
   X.add(a[0][2*i+k] if i==0 and av>>k&1 else -a[0][2*i+k])
  for i,j in product(range(3),range(2)):
   X.add(a[2][4*(3+j)+i] if (v>>i&1) and (wv>>j&1) else -a[2][4*(3+j)+i])
  for k,j in product(range(2),range(2)):
   X.add(a[1][5*k+3+j] if bv>>(2*k+j)&1 else -a[1][5*k+3+j])
  O=[[[X.sum([a[h][j]for j in bits(u)])for u in transpose(G0[k][h],DS[h])]for h in range(3)]for k in range(7)]
  H.append(O)
 for t in range(1,4):X.le(S[t-1][0],S[t][0])
 for q in CHK:
  i,r=divmod(q,200);j,k=divmod(r,20)
  W=[X.and_(a[i],b[j],c[k])for T0 in H for a,b,c in T0]+[X.and_(a[i],b[j],c[k])for a,b,c in S]
  X.xor_(W,(T>>q)&1)
 p=Path(f'binary425-D257-order7-case{case}-basis{ix:02}.xcnf');X.write(p)
 print('built',p,X.N,len(X.cnf),len(X.xor),'dual',v,flush=True)
 with p.with_suffix('.solver.log').open('w')as f:
  r=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(limit),str(p)],stdout=f,stderr=f)
 print('STATUS',case,ix,r.returncode,flush=True)
 if r.returncode==10:
  log=p.with_suffix('.solver.log').read_text();pos={int(y)for l in log.splitlines()if l.startswith('v ')for y in l[2:].split()if int(y)>0}
  O=[]
  for Z in seed:
   w=[sum(1<<i for i,j in enumerate(a)if j in pos)for a in Z]
   for _ in range(7):O.append(w);w=[app(S,v)for S,v in zip(G,w)]
  for Z in fseed:O.append([app(X,sum(1<<i for i,j in enumerate(a)if j in pos))for X,a in zip(K,Z)])
  assert replay(O)and len(O)==32
  p.with_suffix('.EXACT.json').write_text(json.dumps(dict(shape=[4,2,5],terms=O,G=G,basis=o))+'\n')
  print('EXACT',len(O),flush=True)
 return r.returncode
if __name__=='__main__':
 c,limit=map(int,sys.argv[1:]);sz,A=census()
 print('compact basis count',sz,'classes',len(A),flush=True)
 Path('binary425-D257-order7-compact-bases.json').write_text(json.dumps(dict(bases=sz,classes=A),indent=2)+'\n')
 for k,o in enumerate(A):
  if case_encode(c,k,o,limit)==10:break
