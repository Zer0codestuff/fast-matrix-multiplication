"""Exact binary (22,1,0,9), clean palette 3, with mandatory overlap constraints."""
from binary425_D243_order4_pure_orbit_SAT import CNF,replay
from binary425_D266_inner_extremal_444_SAT import solver_space,dy
from binary425_D240_order4_invariant_linear_obstruction import bits
from itertools import product,permutations
from pathlib import Path
import json,sys,subprocess
def ghost_orbits():
 ga=[(1,2,4,u)for u in range(8,16)]
 gb=[(1,2,4,u,v)for u in range(8,32)for v in range(8,32)if u>>3!=v>>3]
 def act(p,x):return sum(1<<p[i]for i in bits(x&7))|(x&~7)
 def orb(s,G):
  return {__import__('functools').reduce(int.__xor__,(g[i]for i in bits(s)),0)for g in G}
 seen=set(product(range(1,16),range(1,32)));R=[]
 while seen:
  a,b=min(seen);R.append((a,b))
  for p in permutations(range(3)):seen.difference_update(product(orb(act(p,a),ga),orb(act(p,b),gb)))
 return R
def chart(gi,D,q,lim):
 R=ghost_orbits();ga,gb=R[gi];X=CNF()
 V=lambda k:[X.fresh()for _ in range(k)]
 const=lambda n,b:[X.one if n>>i&1 else X.zero for i in range(b)]
 G=const(dy(ga,gb,5),20)
 dot=lambda a,b:[X.and_(x,y)for x,y in product(a,b)]
 def span(P,T,guard=None):
  eta=V(len(P))
  for i,t in enumerate(T):
   S=[X.and_(c,v[i])for c,v in zip(eta,P)]
   l=X.sum(S+[t])
   if guard is None:X.add(-l)
   else:X.add(-guard,-l)
  return eta
 def sep(P,T):
  w=V(20)
  for z in P:X.xor_([X.and_(a,b)for a,b in zip(w,z)],0)
  X.xor_([X.and_(a,b)for a,b in zip(w,T)],1)
 dd=(D,8-D)
 L=[[ (const(1<<i,4),const(1<<i,5))for i in range(3)]]
 for r in dd:
  J=[(V(4),V(5))for _ in range(r)]
  for i,(a,b)in enumerate(J):
   X.add(*a);X.add(*b)
   if i:X.le(J[i-1][0]+J[i-1][1],a+b)
  L.append(J)
 P=[[dot(a,b)for a,b in J]for J in L]
 for j in (1,2):sep(P[j],G)
 H=[];Z=[];A1=[];A2=[]
 for i in range(3):
  a,b=L[0][i];U=[];B=[];prev=None
  for _ in range(3):
   u,v=V(4),V(5);e=X.fresh()
   r=dot(u,v);s=dot([X.sum((x,y))for x,y in zip(a,u)],[X.sum((x,y))for x,y in zip(b,v)])
   Gs=[X.and_(e,x)for x in G]
   span(P[1],[X.sum((x,y))for x,y in zip(r,Gs)])
   span(P[2],[X.sum((x,y))for x,y in zip(s,Gs)])
   A1.append(r);A2.append(s)
   Z.append(dot(a,v));H.append((a,u,v,b))
   U.append(u);B.append(v)
   if prev is not None:X.le(prev,u+v)
   prev=u+v
  for Q,t in ((U,a),(B,b)):
   for n in range(1,8):
    S=[X.sum([Q[j][k]for j in bits(n)])for k in range(len(t))]
    X.add(*S);X.add(*[X.sum(pair)for pair in zip(S,t)])
 C=[v for P0 in P for v in P0];CZ=C+Z
 for i in range(20):
  w=V(20)
  for j,t in enumerate(CZ):X.xor_([X.and_(a,b)for a,b in zip(w,t)],int(i==j))
 if q==0:
  co=span(C,G)
  p0=0
  for lane in range(3):
   g=[X.sum([X.and_(co[p0+j],v[i])for j,v in enumerate(P[lane])])for i in range(20)]
   if lane:span(A1 if lane==1 else A2,g)
   p0+=len(P[lane])
  span(A1,G);span(A2,G)
 else:
  co=span(CZ,G)
  X.add(*co[11:])
  for i,guard in enumerate(co[11:]):
   span(A1[:i]+A1[i+1:],G,guard);span(A2[:i]+A2[i+1:],G,guard)
 stem=f'binary425-D318-clean3-one-ortho-d{D}-g{gi:02}-q{q}'
 p=Path(stem+'.xcnf');X.write(p)
 print('built',p,(ga,gb),X.N,len(X.cnf),len(X.xor),flush=True)
 with p.with_suffix('.solver.log').open('w')as f:
  r=subprocess.run(['../astra-F/sat-local/cms/build/cryptominisat5','--verb','0','--threads','1','--maxtime',str(lim),str(p)],stdout=f,stderr=f)
 print('STATUS',D,gi,q,r.returncode,flush=True)
 if r.returncode==10:
  log=p.with_suffix('.solver.log').read_text()
  pos={int(y)for l in log.splitlines()if l.startswith('v ')for y in l[2:].split()if int(y)>0}
  def word(l):return sum(1<<i for i,v in enumerate(l)if (v>0)==(abs(v) in pos))
  def expand_A(a,p):return sum(p<<(2*i)for i in bits(a))
  def expand_B(b,q):return sum(b<<(5*i)for i in bits(q))
  F=[]
  for h,J in enumerate(L):
   proj=[3,5,1][h]
   for A,B in J:
    a,b=word(A),word(B)
    for M in (proj,proj^9):
     a0,b0=next((x,y)for x,y in product(range(1,4),repeat=2)if dy(x,y,2)==M)
     F.append((expand_A(a,a0),expand_B(b,b0)))
  F.append((expand_A(ga,2),expand_B(gb,1))) # E10: clean color0
  for A,U,V0,B in H:
   a,u,v,b=map(word,(A,U,V0,B))
   F.append((expand_A(a,1)^expand_A(u,2),expand_B(v,1)^expand_B(b,2)))
  WW=[dy(a,b,10)for a,b in F]
  J=[sum(1<<((2*i+k)*10+(5*k+j))for k in range(2))for j,i in product(range(5),range(4))]
  W=solver_space(WW,J)
  O=[(a,b,sum(1<<j for j,x in enumerate(W)if x>>i&1))for i,(a,b)in enumerate(F)]
  assert replay(O)and len(O)==32 and all(all(t)for t in O)
  p.with_suffix('.EXACT.json').write_text(json.dumps(dict(shape=[4,2,5],terms=O,ghost=(ga,gb),q=q,affected=dd))+'\n')
  print('EXACT',len(O),flush=True)
 return r.returncode
if __name__=='__main__':
 lo,hi,lim=map(int,sys.argv[1:]);R=ghost_orbits();print('ghost atlas',R,flush=True)
 for g in range(lo,min(hi,len(R))):
  for d,q in product((3,4),range(2)):
   if chart(g,d,q,lim)==10:break
