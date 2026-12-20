"""Exact C4 lifts with a pinned compact equivariant scheme from D246."""
from binary425_D243_order4_pure_orbit_SAT import CNF, actionP, cycle_chart, replay
from binary425_D240_order4_invariant_linear_obstruction import app,bits,compose,cols_id,add,invariants,algebra,inv_order4,T
from binary425_D247_compressed_pure_involution_SAT import act_case,replay as compact_replay
from itertools import product
from pathlib import Path
import subprocess,sys,json

def red(v,E):
 w=0
 while v:
  i=v.bit_length()-1
  if i not in E:w^=1<<i;v^=1<<i
  else:v^=E[i]
 return w
def colbasis(P):
 R=cycle_chart(P);S=compose(R,R);Rinv=inv_order4(R)
 K=invariants(add(S,cols_id(5)));a=len(K)
 b=[]
 for x in range(1,32):
  if app(S,x)!=x:continue
  y=app(Rinv,x)
  E=algebra(b+[x,y])[0]
  if len(E)==len(b)+2:b.extend((x,y))
  if len(b)==2*(a-len(invariants(add(R,cols_id(5))))):break
 for x in range(1,32):
  if app(S,x)!=x or app(Rinv,x)!=x:continue
  if len(algebra(b+[x])[0])>len(b):b.append(x)
 assert len(b)==a
 return b
def compress_seed(c,J,variant):
 n,D,G,target,odd,checks=act_case(c,J)
 if variant>=2:
  P=Path(f'binary425-D251-compact-case{c}-inner{J}-equivariant-pool.json')
  S=json.loads(P.read_text())['seeds'][variant-2][2]
  O=[v for x in S for v in (x,[sum(1<<g[a]for a in bits(w))for w,g in zip(x,G)])]
  assert compact_replay(n,D,O,target)
  return S
 if variant:
  f=Path(f'binary425-D247-compressed-case{c}-inner{J}-screen1-EXACT.json')
  S=json.loads(f.read_text())['terms'];assert compact_replay(n,D,S,target)
  return S[::2]
 if c==0:
  seen=set();S=[]
  for i,k,j in product(range(2),range(2),range(n)):
   x=(1<<(2*i+k),1<<(n*k+j),1<<(2*j+i))
   if x in seen:continue
   y=tuple(sum(1<<g[a]for a in bits(w))for w,g in zip(x,G));assert x!=y
   seen.update([x,y]);S.append(x)
  assert len(S)==6
 else:
  assert c==1
  U=[9,12,1,8,3,5,10];B=[9,1,10,5,8,3,12];W=[9,10,12,3,5,8,1]
  pos=(0,2);S=[]
  for a,b,w in zip(U,B,W):
   b1=sum(1<<(n*(i//2)+pos[i%2])for i in bits(b))
   w1=sum(1<<(2*pos[i//2]+i%2)for i in bits(w))
   S.append((a,b1,w1))
 O=[]
 for x in S:O.extend([x,tuple(sum(1<<g[a]for a in bits(w))for w,g in zip(x,G))])
 assert compact_replay(n,D,O,target)and len(O)==2*len(S)
 return S

def construct(I,J,variant,lim,maskW=1):
 L=[[4],([2] if J else [1,1]),[[4,1],[3,2],[3,1,1]][I]]
 tag=f'binary425-D248-C4-compact-lift-case{I}-inner{J}-seed{variant}'+('' if maskW else '-freeW')
 F=CNF();G,chk,GT=actionP(L)
 Rh=colbasis(L[2]);Er=[5,10];a=len(Rh);ghost=5-a;q=ghost
 ct=[[sum(1<<(2*i+k)for i in bits(w))for w in Er for k in range(2)],
     [sum(1<<(5*k+i)for i in bits(w))for k in range(2)for w in Rh]]
 Ec=[sum(1<<(4*j+i)for j,i in product(bits(c),bits(r)))for c in Rh for r in Er]
 assert len(Ec)==2*a
 S=compress_seed(I,J,variant);assert len(S)==8-q
 # Verify the explicit compact representation of the induced h action.
 _,_,G_small,_,_,_=act_case(I,J)
 for p,L0 in enumerate(ct):
  for i,t in enumerate(L0):
   u=sum(((v&t).bit_count()%2)<<j for j,v in enumerate(G[p]))
   assert u==L0[G_small[p][i]],(p,i,u,L0[G_small[p][i]])
 for i,t in enumerate(Ec):assert app(G[2],t)==Ec[G_small[2][i]]
 V=[]; seeds=[]
 for i in range(8):
  slot=[[F.fresh()for _ in range(d)]for d in (8,10,20)];seeds.append(slot)
  for a0 in range(3):F.add(*slot[a0])
  orb=[[[F.sum([slot[a0][j]for j in bits(z)])for z in GT[a0][k]]for a0 in range(3)]for k in range(4)]
  F.add(*[F.sum((x,y))for a0 in range(3)for x,y in zip(orb[0][a0],orb[2][a0])if x!=y]);V.append(orb)
 for k,(A,B,w) in enumerate(S):
  for p,Q in enumerate((A,B)):
   for i,x in enumerate(ct[p]):F.xor_([V[k][0][p][j]for j in bits(x)],(Q>>i)&1)
 # Rank of ghost directions and fixed compact W after projection.
 norms=[[F.sum((orbit[k][2][i],orbit[(k+2)%4][2][i]))for i in range(20)]for orbit in V for k in (0,1)]
 N=add(compose(G[2],G[2]),cols_id(20));E=algebra(Ec)[0]
 ND=[red(x,E)for x in N];piv=sorted(algebra(ND)[0]);assert len(piv)==2*q
 J0=norms[2*len(S):]
 FF=[[F.sum([x[j]for j,z in enumerate([red(1<<k,E)for k in range(20)])if z>>d&1])for d in piv]for x in J0]
 for x in range(1,1<<(2*q)):F.add(*[F.sum([FF[i][d]for i in bits(x)])for d in range(2*q)])
 for k,(_,_,v) in enumerate(S if maskW else []):
  off=app(Ec,v)
  pred=[F.fresh()for _ in range(2*q)]
  for i in range(20):
   rhs=(off>>i)&1
   F.xor_([norms[2*k][i]]+[F.and_(pred[j],J0[j][i])for j in range(2*q)],rhs)
 for Q in chk:
  i,r=divmod(Q,200);j,k=divmod(r,20)
  W=[F.and_(a[i],b[j],c[k])for orb in V for a,b,c in orb]
  F.xor_(W,(T>>Q)&1)
 p=Path(tag+'.xcnf');F.write(p)
 print('built',p,F.N,len(F.cnf),len(F.xor),'ghost',2*q,flush=True)
 with Path(tag+'.solver.log').open('w')as w:
  res=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(lim),str(p)],stdout=w,stderr=w)
 print('STATUS',I,J,variant,res.returncode,flush=True)
 if res.returncode==10:
  log=Path(tag+'.solver.log').read_text()
  pos={int(y)for l in log.splitlines()if l.startswith('v ')for y in l[2:].split()if int(y)>0}
  O=[]
  for Z in seeds:
   w=[sum(1<<i for i,j in enumerate(a)if j in pos)for a in Z]
   for _ in range(4):O.append(w);w=[app(S,v)for S,v in zip(G,w)]
  assert replay(O)and len(O)==32
  Path(tag+'-EXACT.json').write_text(json.dumps(dict(shape=[4,2,5],terms=O,orbit_partitions=L))+'\n')
  print('EXACT',len(O),flush=True)

if __name__=='__main__':construct(*map(int,sys.argv[1:]))
