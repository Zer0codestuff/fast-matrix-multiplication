#!/usr/bin/env python3
"""Arbitrary sheets: exact Γ and D holonomies, tile gauges, and ordered tape."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
rt=Path(__file__).parent
src=(rt/'replay_rr_sunit_intercept_periodic_random_cover.py').read_text()
ctx={'__file__':str(rt/'replay_rr_sunit_intercept_periodic_random_cover.py')}
exec(src[:src.index('# Force cycle')],ctx)
globals().update({k:ctx[k] for k in ('m','Q','D','Ad','Xd','Cd','V','h','S','R','pa','px','w','Err','mul','pw','inv','pc','Z','zi','rng','perm')})
b=80; sheetmask=(1<<b)-1; z=Z
def i_cos(a):return a & ~15
def j_cos(x):return mul(zi,mul(Z,x) & ~15)
istar=0x5e0;jstar=mul(zi,0x710)
assert i_cos(istar)==istar and j_cos(jstar)==jstar
def tau(i,j,g,direction=1):
 return (g+direction)&sheetmask if (i,j)==(istar,jstar) else g
P={}
def get(key):
 if key not in P:P[key]=perm()
 return P[key]
def quot(e):return tuple((a,c) for a,c,h0 in e)
def move(l,x):
 a,c,g=l
 return x,c^pc(mul(a,x)),tau(i_cos(a),j_cos(x),g)
def back(r,a):
 x,c,g=r
 return a,c^pc(mul(a,x)),tau(i_cos(a),j_cos(x),g,-1)
def walk4(l,a1,x0,x1):
 return back(move(back(move(l,x0),a1),x1),l[0])
stats=Counter()
for g in (0,1,sheetmask,1<<79):
 for c in Cd:
  assert walk4((0,0,g),1,0,c)==(0,c,g)
  stats["C_intercept_holonomies"]+=1
 L=(0,0,g)
 M=walk4(L,istar,jstar,0)
 assert M[2]==(g-1)&sheetmask
 assert walk4(M,1,0,M[1])==(0,0,(g-1)&sheetmask)
 stats["sheet_generator_wrap_controls"]+=1
A0=(0,1,1^inv(z));X0=(0,1,z)
cycle=[]; l=(0,0,0)
for i in range(3):
 r=move(l,X0[(i+1)%3])
 cycle.append((l,r))
 ll=back(r,A0[(i+1)%3])
 assert move(ll,r[0])==r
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
data_mod=15
def mm(A,B):return tuple((A[2*i]*B[j]+A[2*i+1]*B[2+j])%data_mod for i in range(2) for j in range(2))
def sc(c,X):return tuple(c*v%data_mod for v in X)
def summ(X):
 q=[0]*4
 for V0 in X:q=[(a+b)%data_mod for a,b in zip(q,V0)]
 return tuple(q)
def mat():return tuple(rng.randrange(data_mod) for _ in range(4))
for a0,x0 in [(0,0),(0x150,mul(zi,0x3e0)),(0x2d0,mul(zi,0x1b0)),(istar,jstar)]:
 def trl(l,ga):
  a,c=l
  return a^a0,c^pc(mul(a,x0)),ga
 def trr(r,ga):
  x,c=r
  return x^x0,c^pc(mul(a0,x0)^mul(a0,x)),tau(i_cos(a0),j_cos(x0),ga)
 pattern={e:get(quot((trl(e[0],0),trr(e[1],0)))) for e in keys}
 for j,ga in enumerate([0,1,1<<79,sheetmask]+[rng.randrange(1<<b) for i in range(31)]):
  for e in keys:
   l,r=e
   al,ar=trl(l,ga),trr(r,ga)
   assert move(al,ar[0])==ar
   assert get(quot((al,ar)))==pattern[e]
   stats['arbitrary_sheet_tile_edge_checks']+=1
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
result=dict(label_degree=m,base_C_dimension=7,sheet_count=1<<b,D=D,
            cycle_holonomy_length=D,ring_modulus=data_mod,**stats)
print(result)
(rt/'RR-SUNIT-ARBITRARY-SHEET-LIFT-ALL-DENSITY-SEPARATION-REPLAY.json').write_text(json.dumps(result,indent=2)+'\n')
