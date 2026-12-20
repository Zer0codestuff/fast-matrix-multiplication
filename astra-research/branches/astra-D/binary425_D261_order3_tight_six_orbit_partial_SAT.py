"""C3 case moved rows=1, fixed inner, moved cols=1, exactly 6 triplets.
Use tight F4 (1,2,3) fixed-column restriction; ignore singleton terms in
the first relaxation by imposing coefficient identity outside their cells.
"""
from binary425_D243_order4_pure_orbit_SAT import CNF
from binary425_D240_order4_invariant_linear_obstruction import bits,app,compose,cols_id,add,transpose,invariants,algebra,pure,T,DS,kron_ab
from itertools import permutations,product,combinations
from pathlib import Path
import sys,json,subprocess
def dy(a,b):return sum(b<<(3*i)for i in bits(a))
def census():
 C=list(product(range(1,4),range(1,8)))
 A={t for t in combinations(C,6)if len(algebra(dy(a,b)for a,b in t)[0])==6};M=len(A)
 L=list(permutations((1,2,3),2));H=[q for q in permutations(range(1,8),3)if len(algebra(q)[0])==3]
 assert len(H)==168
 out=[]
 while A:
  a=min(A);S={tuple(sorted((app(G,x),app(K,y))for x,y in a))for G,K in product(L,H)}
  assert a in S and S<=A;A-=S
  d={0:0}
  for i,(x,y) in enumerate(a):d.update({t^dy(x,y):k^(1<<i)for t,k in list(d.items())})
  b=[0]*6
  for i in range(6):
   for j in bits(d[1<<i]):b[j]|=1<<i
  out.append(dict(basis=[(x,y,z)for (x,y),z in zip(a,b)],size=len(S)))
 assert sum(x['size']for x in out)==M
 return M,out
def action():
 P=[2,3,4,8];Q=[1,2];R=[2,3,4,8,16]
 G=(kron_ab(transpose(compose(Q,Q),2),P),
    kron_ab(transpose(compose(R,R),5),Q),
    kron_ab(transpose(compose(P,P),4),R))
 S=[compose(X,X)for X in G];assert [compose(X,Y)for X,Y in zip(G,S)]==[cols_id(d)for d in DS]
 Z=0
 for i,j,k in product(range(4),range(5),range(2)):Z^=pure(G[0][2*i+k],G[1][5*k+j],G[2][4*j+i])
 assert Z==T
 K=[invariants(add(X,cols_id(n)))for X,n in zip(G,DS)]
 J=[[transpose(A,n)for A,n in zip(X,DS)]for X in ([cols_id(n)for n in DS],G,S)]
 E={}
 # Build the whole norm image, then project away all coordinates
 # where singleton contributions may occur. Use actual coordinate pivots.
 kept=lambda i,j: i<4 or j%5<2
 cells=[(i,j,k)for i,j,k in product(*[range(n)for n in DS])if kept(i,j)]
 M=sum(1<<((10*i+j)*20+k)for i,j,k in cells)
 E=algebra(M & (pure(1<<i,1<<j,1<<k)^pure(G[0][i],G[1][j],G[2][k])^pure(S[0][i],S[1][j],S[2][k]))
           for i,j,k in product(*[range(n)for n in DS]))[0]
 val=[]
 for v in range(1,4):
  s=0
  for X in ([cols_id(n)for n in DS],G,S):
   for i,j in product(bits(app(X[0],1)),bits(app(X[2],v<<8))):s^=1<<(20*i+j)
  if s==sum(1<<(20*(2*i)+8+i)for i in range(2)):val.append(v)
 assert len(val)==1
 return G,J,K,sorted(E),val[0]
def probe(k,o,limit):
 G,J,K,chk,dual=action()
 X=CNF()
 H=[]
 for a,w,b in o['basis']:
  u=[[X.fresh()for _ in range(n)]for n in DS]
  for s in u:X.add(*s)
  for i,j in product(range(2),repeat=2):
   X.add(u[0][2*i+j] if i==0 and a>>j&1 else -u[0][2*i+j])
  for j,i in product(range(3),range(2)):
   X.add(u[2][4*(2+j)+i] if (dual>>i&1) and (w>>j&1) else -u[2][4*(2+j)+i])
  for i,j in product(range(2),range(3)):
   X.add(u[1][5*i+2+j] if b>>(3*i+j)&1 else -u[1][5*i+2+j])
  H.append([[[X.sum([u[h][j]for j in bits(z)])for z in J[t][h]]for h in range(3)]for t in range(3)])
 for q in chk:
  i,r=divmod(q,200);j,k0=divmod(r,20)
  W=[X.and_(a[i],b[j],c[k0])for T0 in H for a,b,c in T0]
  X.xor_(W,(T>>q)&1)
 p=Path(f'binary425-D261-C3-tight-six-partial-basis{k:02}.xcnf');X.write(p)
 with p.with_suffix('.solver.log').open('w')as f:
  v=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(limit),str(p)],stdout=f,stderr=f)
 print('STATUS',k,v.returncode,'orbitsize',o['size'],'vars',X.N,'checks',len(chk),flush=True)
 return v.returncode
if __name__=='__main__':
 lo,hi,lim=map(int,sys.argv[1:]);sz,A=census()
 print('compact basis count',sz,'classes',len(A),flush=True)
 Path('binary425-D261-C3-tight-six-bases.json').write_text(json.dumps(dict(bases=sz,classes=A),indent=2)+'\n')
 for k,o in enumerate(A[lo:hi],lo):probe(k,o,lim)
