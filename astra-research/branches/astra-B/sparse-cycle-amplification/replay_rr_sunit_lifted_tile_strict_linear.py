#!/usr/bin/env python3
"""Finite lifted tape and connected bilinear-cover fixture; no setup claim."""
from pathlib import Path
from collections import Counter
from itertools import product
import json, random
rt=Path(__file__).parent
# Read definitions of the audited finite S-unit local chart, not its execution.
src=(rt/'replay_rr_sunit_palette_strict_linear.py').read_text()
scope={'__file__':str(rt/'replay_rr_sunit_palette_strict_linear.py')}
exec(src[:src.index('rng=random.Random')],scope)
Q=scope['Q'];Ad=scope['Ad'];Xd=scope['Xd'];Cd=scope['Cd'];V=scope['V']
S=scope['S'];R=scope['R'];h=scope['h'];w=scope['w'];Err=scope['Err']
mul=scope['mul'];pa=scope['pa'];px=scope['px'];Acos=scope['Acos'];Xcos=scope['Xcos']
D=3; mod=15
rng=random.Random(3018266)
def perm():
 p=list(range(D));rng.shuffle(p);return tuple(p)
def mm(A,B):return tuple((A[2*i]*B[j]+A[2*i+1]*B[2+j])%mod for i in range(2) for j in range(2))
def sc(c,X):return tuple(c*v%mod for v in X)
def summ(X):
 q=[0]*4
 for M in X:q=[(a+b)%mod for a,b in zip(q,M)]
 return tuple(q)
def mat():return tuple(rng.randrange(mod) for _ in range(4))
packets=[]
for t in range(2):
 cs=sorted({min(x^mul(R[t],v) for v in V) for x in Xd})
 bank=[]
 for xc,ac,bc in product(cs,Ad,Cd):
  if px(xc)^pa(ac)!=t:continue
  if len(bank)>=9:break
  a=[ac^mul(S[t],v) for v in V]
  x=[xc^mul(R[t],v) for v in V]
  b=[bc^mul(mul(S[t],xc),v)^h(i) for i,v in enumerate(V)]
  y=[bb^mul(aa,xx) for aa,xx,bb in zip(a,x,b)]
  bank.append(tuple(zip(zip(a,b),zip(x,y))))
 packets+=bank
baseedges=set(e for p in packets for e in p)
assert len(baseedges)==72
pattern=[{e:perm() for e in baseedges} for j in range(3)]
stats=Counter()
lookupall=Counter([0,1,0,1,2])
for tix,tag in enumerate([0,1,0,1,2]):
 P=pattern[tag]
 a0,x0=Acos[tix],Xcos[tix+1]
 ltag={l:perm() for l,r in baseedges};rtag={r:perm() for l,r in baseedges}
 L={};B={}
 for (a,b),(x,y) in baseedges:
  lg=(a^a0,b^mul(a,x0));rg=(x^x0,y^mul(a0,x0)^mul(a0,x))
  assert rg[1]==lg[1]^mul(lg[0],rg[0])
  for c in range(D):
   L.setdefault((lg,ltag[a,b][c]),tuple(mat() for _ in range(w)))
   B.setdefault((rg,rtag[x,y][c]),tuple(mat() for _ in range(w)))
 def left(l,c):
  a,b=l
  return L[(a^a0,b^mul(a,x0)),ltag[l][c]]
 def right(r,c):
  x,y=r
  return B[(x^x0,y^mul(a0,x0)^mul(a0,x)),rtag[r][c]]
 full=set()
 for p in packets:
  for c in range(D):
   for j,e in enumerate(p):
    l,r=e
    key=l,ltag[l][c],r,rtag[r][P[e][c]]
    assert key not in full
    full.add(key)
 assert len(full)==D*len(baseedges)
 stats['all_lifted_edges']+=len(full)
 if lookupall[tag]<2:
  for (l,r) in baseedges:
   for c in range(D):
    if rng.randrange(5)==0:continue
    tmp=summ(mm(a,b) for a,b in zip(left(l,c),right(r,P[l,r][c])))
    assert len(tmp)==4
    stats['rare_exact_products']+=w
    stats['retained_outputs']+=1
  continue
 # Bank is compiled on all D^2 literal tag pairs of all known base keys.
 bankbase=set((p[u][0],p[z][1],l,r) for p in packets for j in range(4)
              for u,z,l,r,c in Err[j][3])
 Bank={}
 for Lr,Rr,l,r in bankbase:
  for c,c2 in product(range(D),repeat=2):
   Bank[Lr,Rr,l,r,c,c2]=mm(left(Lr,c)[l],right(Rr,c2)[r])
 assert len(Bank)==D*D*len(bankbase)
 stats['saturated_tagged_keys']+=len(Bank)
 for p in packets:
  for c in range(D):
   AA=[left(e[0],c) for e in p]; cc=[P[e][c] for e in p]
   BB=[right(e[1],btag) for e,btag in zip(p,cc)]
   for j in range(4):
    if rng.randrange(5)==0:
     stats['skipped_private_products']+=1
     continue
    aa,bb,G,E=Err[j]
    terms=[sc(-1,mm(summ(sc(v,AA[i][l]) for i,l,v in aa),
                    summ(sc(v,BB[i][l]) for i,l,v in bb)))]
    for group in G:
     terms.append(mm(summ(sc(v,AA[i][l]) for i,l,v in group),
                     summ(sc(v,BB[i][l]) for i,l,v in group)))
    wrong=terms.copy()
    for u,z,l,r,mu in E:
     br,bc=p[u][0],p[z][1]
     k=br,bc,l,r,c,cc[z]
     terms.append(sc(-mu,Bank[k]))
     wrong.append(sc(-mu,mm(BB[z][r],AA[u][l])))
     if (br,bc) in P and cc[z]!=P[br,bc][c]:
      stats['on_base_crosses_not_in_its_lift']+=1
     stats['ordered_cross_bank_reads']+=1
    assert summ(terms)==summ(mm(AA[j][l],BB[j][l]) for l in range(w))
    stats['wrong_order_mutants']+=summ(terms)!=summ(wrong)
    stats['retained_outputs']+=1
    stats['private_exact_products']+=1
# Verify one-pattern reduction and block singular norms for H(a,x)=pi(a^2 x).
D2=4
pi=lambda z:z&3
H=lambda a,x:pi(mul(mul(a,a),x))
for tile,a0,x0 in [(0,Acos[0],Xcos[0]),(1,Acos[2],Xcos[3]),(2,Acos[4],Xcos[5])]:
 for a,x,tag in product(Ad,Xd,range(D2)):
  u=tag^H(a,x0)  # translate the left local tag; self-inverse
  v=u^H(a^a0,x^x0) # true physical lifted update
  vv=v^H(a0,x)^H(a0,x0)
  assert vv==tag^H(a,x)
  stats['bilinear_cover_gauge_checks']+=1
# At zero lambda,u use constant coefficient; other character rows
# orthogonality is the exact sum over x, inferred from binary trace pairing.
def trace(a):
 s=0
 for _ in range(7):s^=a;a=mul(a,a)
 assert s in (0,1);return s
dual=[]
for mu in range(D2):
 u=next(u for u in range(Q) if all(trace(mul(u,z))==((mu&pi(z)).bit_count()%2) for z in range(Q)))
 dual.append(u)
assert len(set(dual))==D2
for lam,u in product(range(Q),dual):
 C=Counter(mul(lam,a)^mul(u,mul(a,a)) for a in range(Q))
 if (lam,u)==(0,0):assert max(C.values())==Q
 else:
  assert max(C.values())<=2
  stats['nontrivial_fourier_blocks']+=1
  stats['repeat_row_blocks']+=max(C.values())==2
assert stats['on_base_crosses_not_in_its_lift']>0 and stats['wrong_order_mutants']>0
result=dict(label_degree=7,tag_degree=D,bilinear_tag_degree=D2,pattern_counts=dict(lookupall),**stats)
print(result)
(rt/'RR-SUNIT-PALETTE-LIFTED-TILE-STRICT-LINEAR-REPLAY.json').write_text(json.dumps(result,indent=2)+'\n')
