#!/usr/bin/env python3
"""Artificial intercepts beyond the ambient field: exact labels and signed ring tape."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
rt=Path(__file__).parent
src=(rt/'replay_rr_sunit_intercept_periodic_random_cover.py').read_text()
ctx={'__file__':str(rt/'replay_rr_sunit_intercept_periodic_random_cover.py')}
exec(src[:src.index('# Force cycle')],ctx)
globals().update({k:ctx[k] for k in ('m','Q','D','Ad','Xd','Cd','V','h','S','R','pa','px','w','Err','mul','pw','inv','pc','Z','zi','rng','perm')})
b=18; M=m*m; z=Z
def puredyad(a,x):
 return sum(x<<(m*i) for i in range(m) if a>>i&1)
def pack(row):
 return sum(1<<j for j in row)
def add(B,a):
 while a:
  i=a.bit_length()-1
  if i not in B:B[i]=a;return True
  a^=B[i]
 return False
con={}
for i,j in product(range(4),repeat=2):add(con,puredyad(1<<i,mul(zi,1<<j)))
add(con,puredyad(1,1)^puredyad(inv(z),z))
# Build basis of the annihilator: each lower pivot is solved first.
ann=[]
for j in range(M):
 if j in con:continue
 a=1<<j
 for i in sorted(con):
  if (a&con[i]).bit_count()%2:a|=1<<i
 assert not any((a&u).bit_count()%2 for u in con.values())
 ann.append(a)
FC=[pack(m*i+j for i,j in product(range(m),repeat=2) if mul(Z,pc(mul(1<<i,1<<j)))>>r&1) for r in range(7)]
rows={}
assert all(add(rows,a) for a in FC)
Hrows=[]
for a in ann:
 if add(rows,a):Hrows.append(a)
 if len(Hrows)==b:break
assert len(Hrows)==b and len(rows)==7+b
def H(a,x):
 p=puredyad(a,x)
 return sum((p&r).bit_count()%2<<i for i,r in enumerate(Hrows))
assert b>m and all(H(a,x)==0 for a,x in product(Ad,Xd))
assert H(1,1)==H(inv(z),z)
def F(a,x):return pc(mul(a,x)),H(a,x)
def xor(p,q):return tuple(a^b for a,b in zip(p,q))
vol={}
for i,j in product(range(m),repeat=2):
 c,h0=F(1<<i,1<<j)
 add(vol,mul(Z,c)|(h0<<7))
assert len(vol)==7+b
P={}
def get(key):
 if key not in P:P[key]=perm()
 return P[key]
def quot(e):return tuple((a,c) for a,c,h0 in e)
def move(l,x):
 a,c,g=l
 b0,b1=F(a,x)
 return x,c^b0,g^b1
A0=(0,1,1^inv(z));X0=(0,1,z)
cycle=[]; l=(0,0,0)
for i in range(3):
 r=move(l,X0[(i+1)%3])
 cycle.append((l,r))
 a=A0[(i+1)%3]; x,c,g=r
 b0,b1=F(a,x)
 ll=(a,c^b0,g^b1)
 assert move(ll,x)==r
 cycle.append((ll,r));l=ll
assert l==(0,0,0)
ck=[quot(e) for e in cycle]
assert len(set(ck))==6
for v in ck[:-1]:get(v)
last=[None]*D
for c in range(D):
 v=c
 for i,t in enumerate(ck[:-1]):v=P[t][v] if i%2==0 else P[t].index(v)
 last[(c+1)%D]=v
P[ck[-1]]=tuple(last)
for c in range(D):
 v=c
 for i,t in enumerate(ck):v=P[t][v] if i%2==0 else P[t].index(v)
 assert v==(c+1)%D
# Start with the same exact local S-unit tile and 4-point matchings.
packets=[]
for t in range(2):
 cs=sorted({min(x^mul(R[t],v) for v in V) for x in Xd})
 more=[]
 for xc,ac,bc in product(cs,Ad,Cd):
  if px(xc)^pa(ac)!=t:continue
  if len(more)==6:break
  a=[ac^mul(S[t],v) for v in V]
  x=[xc^mul(R[t],v) for v in V]
  b0=[bc^mul(mul(S[t],xc),v)^h(i) for i,v in enumerate(V)]
  y=[bb^mul(aa,xx) for aa,xx,bb in zip(a,x,b0)]
  more.append(tuple(zip(zip(a,b0),zip(x,y))))
 packets+=more
keys=set(e for p in packets for e in p)
assert len(keys)==48
stats=Counter()
data_mod=15
def mm(A,B):return tuple((A[2*i]*B[j]+A[2*i+1]*B[2+j])%data_mod for i in range(2) for j in range(2))
def sc(c,X):return tuple(c*v%data_mod for v in X)
def summ(X):
 q=[0]*4
 for V0 in X:q=[(a+b)%data_mod for a,b in zip(q,V0)]
 return tuple(q)
def mat():return tuple(rng.randrange(data_mod) for _ in range(4))
for a0,x0 in [(0,0),(0x150,mul(zi,0x3e0)),(0x2d0,mul(zi,0x1b0))]:
 def trl(l,ga):
  a,c=l; f,g=F(a,x0)
  return a^a0,c^f,ga^g
 def trr(r,ga):
  x,c=r; f,g=xor(F(a0,x0),F(a0,x))
  return x^x0,c^f,ga^g
 pattern={e:get(quot((trl(e[0],0),trr(e[1],0)))) for e in keys}
 for j,ga in enumerate([0,1,1<<17,(1<<18)-1]+[rng.randrange(1<<b) for i in range(31)]):
  for e in keys:
   l,r=e
   al,ar=trl(l,ga),trr(r,ga)
   assert move(al,ar[0])==ar
   assert get(quot((al,ar)))==pattern[e]
   stats['artificial_tile_edge_checks']+=1
  if j>=4:continue
  LL={ (a,c,g,t):tuple(mat() for _ in range(w)) for a,c,g in {trl(l,ga) for l,r in keys} for t in range(D)}
  RR={ (x,c,g,t):tuple(mat() for _ in range(w)) for x,c,g in {trr(r,ga) for l,r in keys} for t in range(D)}
  def left(a,c):return LL[(*trl(a,ga),c)]
  def right(x,c):return RR[(*trr(x,ga),c)]
  Bank={}
  for p in packets:
   for c in range(D):
    AA=[left(e[0],c) for e in p]; ct=[pattern[e][c] for e in p]
    BB=[right(e[1],j) for e,j in zip(p,ct)]
    for j in range(4):
     aa,bb,G,E=Err[j]
     terms=[sc(-1,mm(summ(sc(v,AA[i][l]) for i,l,v in aa),
                     summ(sc(v,BB[i][l]) for i,l,v in bb)))]
     for g in G:
      terms.append(mm(summ(sc(v,AA[i][l]) for i,l,v in g),
                     summ(sc(v,BB[i][l]) for i,l,v in g)))
     wrong=terms.copy()
     for u,z,r,s,mu in E:
      pl,pr=p[u][0],p[z][1]
      bk=(pl,pr,r,s,c,ct[z])
      if bk not in Bank:Bank[bk]=mm(left(pl,c)[r],right(pr,ct[z])[s])
      terms.append(sc(-mu,Bank[bk]))
      wrong.append(sc(-mu,mm(right(pr,ct[z])[s],left(pl,c)[r])))
      stats['ordered_cross_bank_reads']+=1
     correct=summ(mm(AA[j][l],BB[j][l]) for l in range(w))
     assert summ(terms)==correct
     stats['wrong_order_mutants']+=summ(wrong)!=correct
     stats['ordered_tape_outputs']+=1
assert stats['wrong_order_mutants']>0
result=dict(label_degree=m,base_C_dimension=7,artificial_B_dimension=b,D=D,
            total_voltage_rank=len(vol),cycle_holonomy_length=D,ring_modulus=data_mod,**stats)
print(result)
(rt/'RR-SUNIT-ARTIFICIAL-INTERCEPT-VOLTAGE-ALL-DENSITIES-REPLAY.json').write_text(json.dumps(result,indent=2)+'\n')
