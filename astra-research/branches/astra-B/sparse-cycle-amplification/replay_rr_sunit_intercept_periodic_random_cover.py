#!/usr/bin/env python3
"""Exact proper-intercept quotient/cover replay, ordered tape, and 6-cycle holonomy."""
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import json, random
rt=Path(__file__).parent
base=(rt/'replay_rr_sunit_palette_strict_linear.py').read_text()
scope={'__file__':str(rt/'replay_rr_sunit_palette_strict_linear.py')}
exec(base[:base.index('rng=random.Random')],scope)
V=scope['V']; h=scope['h']; Err=scope['Err']; bar=scope['bar'];trace=scope['trace']; J=scope['J']
w=scope['w'];m=11;Q=1<<m;modpoly=Q|5;D=3;data_mod=15
rng=random.Random(9383909)
def mul(a,b):
 v=0
 while b:
  if b&1:v^=a
  a<<=1;b>>=1
  if a&Q:a^=modpoly
 return v
def pw(a,n):
 r=1
 while n:
  if n&1:r=mul(r,a)
  a=mul(a,a);n>>=1
 return r
# m=11 prime, X^(2^11)=X mod f, f(0)=f(1)=1.
assert pw(2,Q)==2 and modpoly&1 and modpoly.bit_count()%2==1
def inv(a):assert a;return pw(a,Q-2)
Z=2;zi=inv(Z);S=[1,Z];R=[1,zi]
Ad=list(range(16));Xd=[mul(zi,a) for a in range(16)]
Cd=[mul(zi,a) for a in range(128)]
Gamma=[mul(zi,a<<7) for a in range(16)]
assert len({a^b for a in Cd for b in Gamma})==Q
assert all(mul(a,x) in Cd for a,x in product(Ad,Xd))
def pc(y):return mul(zi,mul(Z,y)&127)
def pg(y):return y^pc(y)
pa=lambda a:trace(bar(a))
px=lambda x:trace(J[J[2].index(1)][bar(mul(Z,x))])
assert all(pa(mul(S[t],v))==px(mul(R[t],v))==t*(i&1) for t in (0,1) for i,v in enumerate(V))
def perm():
 p=list(range(D));rng.shuffle(p);return tuple(p)
P={}
def get(key):
 if key not in P:P[key]=perm()
 return P[key]
def quot(e):
 (a,b),(x,y)=e
 assert pc(y)==pc(b^mul(a,x))
 return ((a,pc(b)),(x,pc(y)))
# Force cycle only in the finite fixture; asymptotic proof conditions the random sample.
points=[(0,0),(1,0),(Z,1)]
def line(p,q):
 x,y=p;z,v=q;slope=mul(y^v,inv(x^z))
 return slope,y^mul(slope,x)
Ls=[line(points[i],points[(i+1)%3]) for i in range(3)]
cycle=[]
for i in range(3):
 p=points[(i+1)%3]
 cycle.extend((quot((Ls[i],p)),quot((Ls[(i+1)%3],p))))
assert len(set(cycle))==6
for k in cycle[:-1]:get(k)
last=[None]*D
for c in range(D):
 r=c
 for i,e in enumerate(cycle[:-1]):r=P[e][r] if i%2==0 else P[e].index(r)
 last[(c+1)%D]=r
P[cycle[-1]]=tuple(last)
for c in range(D):
 r=c
 for i,e in enumerate(cycle):r=P[e][r] if i%2==0 else P[e].index(r)
 assert r==(c+1)%D
packets=[]
for t in range(2):
 cs=sorted({min(x^mul(R[t],v) for v in V) for x in Xd})
 more=[]
 for xc,ac,bc in product(cs,Ad,Cd):
  if px(xc)^pa(ac)!=t:continue
  if len(more)==9:break
  a=[ac^mul(S[t],v) for v in V]
  x=[xc^mul(R[t],v) for v in V]
  b=[bc^mul(mul(S[t],xc),v)^h(i) for i,v in enumerate(V)]
  y=[bb^mul(aa,xx) for aa,xx,bb in zip(a,x,b)]
  more.append(tuple(zip(zip(a,b),zip(x,y))))
 packets+=more
keys=set(e for p in packets for e in p)
assert len(keys)==72
def mm(A,B):return tuple((A[2*i]*B[j]+A[2*i+1]*B[2+j])%data_mod for i in range(2) for j in range(2))
def sc(c,X):return tuple(c*v%data_mod for v in X)
def summ(X):
 q=[0]*4
 for V0 in X:q=[(a+b)%data_mod for a,b in zip(q,V0)]
 return tuple(q)
def mat():return tuple(rng.randrange(data_mod) for _ in range(4))
stats=Counter()
Qlift=set();Phys=set()
def taggedproj(u):
 a,b,c=u
 return a,pc(b),c
for group,(a0,x0) in enumerate([(0,0),(0x150,mul(zi,0x3e0)),(0x2d0,mul(zi,0x1b0))]):
 def trl(l,ga):
  a,b=l
  return a^a0,ga^b^mul(a,x0)
 def trr(r,ga):
  x,y=r
  return x^x0,ga^y^mul(a0,x0)^mul(a0,x)
 pattern={e:get(quot((trl(e[0],0),trr(e[1],0)))) for e in keys}
 for j,ga in enumerate(Gamma):
  for e in keys:
   l,r=e
   actual=(trl(l,ga),trr(r,ga));((a,b),(x,y))=actual
   assert y==b^mul(a,x)
   assert pg(y)==pg(b)^pg(mul(a,x))
   q=quot(actual)
   assert get(q)==pattern[e]
   for tag,tag2 in enumerate(pattern[e]):
    L=(a,b,tag);B=(x,y,tag2)
    assert (L,B) not in Phys
    Phys.add((L,B))
    Qlift.add((taggedproj(L),taggedproj(B)))
   stats['periodic_physical_edge_checks']+=D
  if j not in (0,1,8):continue
  LL={ (a,b,c):tuple(mat() for _ in range(w)) for a,b in {trl(l,ga) for l,r in keys} for c in range(D)}
  RR={ (x,y,c):tuple(mat() for _ in range(w)) for x,y in {trr(r,ga) for l,r in keys} for c in range(D)}
  def left(a,c):return LL[(*trl(a,ga),c)]
  def right(x,c):return RR[(*trr(x,ga),c)]
  Bank={}
  for p in packets:
   for c in range(D):
    AA=[left(e[0],c) for e in p];ct=[pattern[e][c] for e in p]
    BB=[right(e[1],j) for e,j in zip(p,ct)]
    for j in range(4):
     aa,bb,G,E=Err[j]
     terms=[sc(-1,mm(summ(sc(v,AA[i][l]) for i,l,v in aa),
                     summ(sc(v,BB[i][l]) for i,l,v in bb)))]
     for g in G:
      terms.append(mm(summ(sc(v,AA[i][l]) for i,l,v in g),
                     summ(sc(v,BB[i][l]) for i,l,v in g)))
     wrong=terms.copy()
     for u,z,l,r,mu in E:
      pl,pr=p[u][0],p[z][1]
      bk=(pl,pr,l,r,c,ct[z])
      if bk not in Bank:Bank[bk]=mm(left(pl,c)[l],right(pr,ct[z])[r])
      terms.append(sc(-mu,Bank[bk]))
      wrong.append(sc(-mu,mm(right(pr,ct[z])[r],left(pl,c)[l])))
      stats['ordered_cross_bank_reads']+=1
     correct=summ(mm(AA[j][l],BB[j][l]) for l in range(w))
     assert summ(terms)==correct
     stats['wrong_order_mutants']+=summ(wrong)!=correct
     stats['ordered_tape_outputs']+=1
fib=Counter((taggedproj(l),taggedproj(r)) for l,r in Phys)
assert len(fib)==len(Qlift) and set(fib.values())=={len(Gamma)}
stats['quotient_tagged_edges']=len(Qlift)
stats['exact_regular_cover_degree']=len(Gamma)
QL=tuple(sorted({l for l,r in Qlift}));QR=tuple(sorted({r for l,r in Qlift}))
PL=tuple(sorted({l for l,r in Phys}));PR=tuple(sorted({r for l,r in Phys}))
for j in range(60):
 left={l for l in QL if rng.randrange(3)==0}
 right={r for r in QR if rng.randrange(3)==0}
 Al={u for u in PL if taggedproj(u) in left and rng.randrange(3+j%4)==0}
 Ar={u for u in PR if taggedproj(u) in right and rng.randrange(3+j%3)==0}
 M=Counter(taggedproj(l) for l in Al);N=Counter(taggedproj(r) for r in Ar)
 actual=sum(l in Al and r in Ar for l,r in Phys)
 weighted=sum(min(M[l],N[r]) for l,r in Qlift)
 layer=sum(sum(M[l]>=i and N[r]>=i for l,r in Qlift) for i in range(1,len(Gamma)+1))
 Aset=[sum(v>=i for v in M.values()) for i in range(1,len(Gamma)+1)]
 Bset=[sum(v>=i for v in N.values()) for i in range(1,len(Gamma)+1)]
 assert actual<=weighted==layer
 assert sum(Aset)==len(Al) and sum(Bset)==len(Ar)
 assert sum(a*b for a,b in zip(Aset,Bset))<=len(Al)*len(Ar)
 stats['strict_weighted_overestimates']+=actual<weighted
 stats['layercake_rectangles']+=1
stats['cycle_holonomy_length']=D
assert stats['wrong_order_mutants']>0 and stats['strict_weighted_overestimates']>0
result=dict(label_degree=m,base_C_dimension=7,lift_tag_degree=D,data_modulus=data_mod,**stats)
print(result)
(rt/'RR-SUNIT-INTERCEPT-PERIODIC-RANDOM-COVER-SHARP-SEPARATION-REPLAY.json').write_text(json.dumps(result,indent=2)+'\n')
