"""Finite six-dyad compact basis census and complete scoped lift cases.

Source is F2 (2,2,4), pure 7 paired orbits, row transposition,
inner identity, columns one transposition and two fixed positions.
"""
from binary425_D247_compressed_pure_involution_SAT import CNF,act_case,bits,replay,app
from binary425_D240_order4_invariant_linear_obstruction import algebra
from itertools import combinations, permutations,product
from pathlib import Path
import json,sys,subprocess
def dy(a,w):return sum(w<<(3*k)for k in bits(a))
def m(a,b):return sum((a[i] if (b>>i)&1 else 0) for i in range(len(a))) # only called through ax below
def ax(a,b):
 z=0
 for i in bits(b):z^=a[i]
 return z
def G():
 L=[(a,b)for a,b in permutations(range(1,4),2)]
 M=[(1,a,b)for a,b in permutations(range(2,8),2)if len(algebra((1,a,b))[0])==3]
 return list(product(L,M))
def census():
 G0=G();assert len(G0)==144
 O=list(product(range(1,4),range(1,8)))
 S=set((a,tuple(sorted(B)))for a in ())
 good=[]
 for c in combinations(range(len(O)),6):
  if len(algebra(dy(*O[i])for i in c)[0])==6:good.append(c)
 S=set(good); ledger=[];seen=set()
 while S:
  c=min(S)
  orb={tuple(sorted(7*(ax(L,O[i][0])-1)+ax(M,O[i][1])-1 for i in c))for L,M in G0}
  assert c in orb and orb<=S
  seen|=orb;S-=orb
  Z=[O[i]for i in c];rows=[0]*6
  B={sum(0 for x in ()):0};B={0:0}
  for i,t in enumerate(Z):
   w=dy(*t)
   B.update({w^v:u^(1<<i)for v,u in list(B.items())})
  assert len(B)==64
  for i in range(6):
   for j in bits(B[1<<i]):rows[j]|=1<<i
  for i in range(6):
   x=0
   for (a,w),u in zip(Z,rows):
    if u>>i&1:x^=dy(a,w)
   assert x==1<<i
  ledger.append(dict(factors=[[a,b,w]for (a,w),b in zip(Z,rows)],orbit_size=len(orb)))
 assert len(seen)==len(good)==sum(x['orbit_size']for x in ledger)
 return dict(total_bases=len(good),classes=ledger)

def lift(o,k,limit):
 tag=f'binary425-D249-nested-compact-basis-{k:03}'
 n,D,G,target,odd,checks=act_case(2,0);assert n==4 and not odd
 F=CNF();seed=[[[F.fresh()for _ in range(d)]for d in D]for _ in range(7)]
 V=[]
 for slot in seed:
  for a in range(3):F.add(*slot[a])
  orb=[slot,[[slot[i][j]for j in G[i]]for i in range(3)]]
  F.add(*[F.sum((x,y))for a in range(3)for x,y in zip(orb[0][a],orb[1][a])if x!=y])
  V.append(orb)
 E=[(5,10),(3,4,8,48,64,128),(15,48,192)]
 wnorm=[[F.sum((x,y))for x,y in zip(orb[0][2],orb[1][2])]for orb in V]
 F.xor_([wnorm[6][0],wnorm[6][1]],1)
 for t,(a,b,w) in enumerate(o['factors']):
  for h,y in enumerate((a,b)):
   for i,x in enumerate(E[h]):F.xor_([V[t][0][h][j]for j in bits(x)],(y>>i)&1)
  lam=F.fresh();tar=ax(E[2],w)
  for i in range(8):F.xor_([wnorm[t][i],F.and_(lam,wnorm[6][i])],(tar>>i)&1)
 for (i,j,k0),rhs in checks:F.xor_([F.and_(a[i],b[j],c[k0])for orb in V for a,b,c in orb],rhs)
 p=Path(tag+'.xcnf');F.write(p)
 with Path(tag+'.solver.log').open('w')as w:
  res=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(limit),str(p)],stdout=w,stderr=w)
 if res.returncode==10:
  log=Path(tag+'.solver.log').read_text()
  pos={int(y)for l in log.splitlines()if l.startswith('v ')for y in l[2:].split()if int(y)>0}
  O=[]
  for Z in seed:
   w=[sum(1<<i for i,j in enumerate(a)if j in pos)for a in Z]
   O.extend([w,[app(S,v)for S,v in zip(G,w)]])
  assert replay(n,D,O,target)and len(O)==14 and all(all(x)for x in O)
  Path(tag+'-EXACT.json').write_text(json.dumps(dict(shape=[2,2,n],terms=O,G=G,compact=o))+'\n')
 print('STATUS',k,res.returncode,'orbit',o['orbit_size'],flush=True)
 return res.returncode

if __name__=='__main__':
 P=Path('binary425-D249-nested-compact-bases.json')
 if P.exists():D=json.loads(P.read_text())
 else:
  D=census();P.write_text(json.dumps(D,indent=2)+'\n')
 print('census',D['total_bases'],len(D['classes']),flush=True)
 lo,hi,limit=map(int,sys.argv[1:])
 for k,o in enumerate(D['classes'][lo:hi],lo):
  if lift(o,k,limit)==10:break
