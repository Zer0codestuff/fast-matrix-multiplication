#!/usr/bin/env python3
"""Bit-packed M2(F2) ordered tape with independent sheet-slot batches."""
from pathlib import Path
from collections import Counter
import json
rt=Path(__file__).parent
src=(rt/'replay_rr_arbitrary_sheet_lift.py').read_text()
ctx={'__file__':str(rt/'replay_rr_arbitrary_sheet_lift.py')}
exec(src[:src.index('b=80;')],ctx)
globals().update({k:ctx[k] for k in ('m','Q','D','Ad','Xd','Cd','V','h','S','R','pa','px','w','Err','mul','inv','pc','Z','zi','rng','perm')})
P=8; J=4;b=5;mask=(1<<P)-1
packets=[]
for t in range(2):
 cs=sorted({min(x^mul(R[t],v) for v in V) for x in Xd})
 more=[]
 for xc,ac,bc in __import__('itertools').product(cs,Ad,Cd):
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
def mm(A,B):
 return tuple((A[2*i]&B[j])^(A[2*i+1]&B[2+j]) for i in range(2) for j in range(2))
def sc(c,M):return M if c%2 else (0,0,0,0)
def XOR(X):
 v=(0,0,0,0)
 for y in X:v=tuple(a^b for a,b in zip(v,y))
 return v
def slot(X,k):return tuple(x>>k&1 for x in X)
def packed_matrices():
 return tuple(tuple(rng.getrandbits(P) for _ in range(4)) for i in range(w))
def rotate(A,B):
 return tuple(((a>>1)|((bb&1)<<(P-1)))&mask for a,bb in zip(A,B))
for special,(a0,x0) in enumerate([(0,0),(0x5e0,mul(zi,0x710))]):
 pattern={e:perm() for e in keys}
 L={};Rhs={}
 def lv(l):
  a,c=l
  return a^a0,c^pc(mul(a,x0))
 def rv(r):
  x,c=r
  return x^x0,c^pc(mul(a0,x)^mul(a0,x0))
 for l,r in keys:
  la,lc=lv(l);rx,rc=rv(r)
  assert rc==pc(lc^mul(la,rx))
  for j in range(J):
   for c in range(D):
    L.setdefault((lv(l),j,c),packed_matrices())
    Rhs.setdefault((rv(r),j,c),packed_matrices())
 def readL(l,j,c):return L[lv(l),j,c]
 def readR(r,j,c):
  x=Rhs[rv(r),j,c]
  if not special:return x
  y=Rhs[rv(r),(j+1)%J,c]
  return tuple(rotate(a,b) for a,b in zip(x,y))
 for j in range(J):
  Bank={}
  for p in packets:
   for c in range(D):
    AA=[readL(e[0],j,c) for e in p]; ct=[pattern[e][c] for e in p]
    BB=[readR(e[1],j,v) for e,v in zip(p,ct)]
    for i,(l,r) in enumerate(p):
     aa,bb,G,E=Err[i]
     terms=[mm(XOR(sc(u,AA[a][ell]) for a,ell,u in aa),
               XOR(sc(u,BB[a][ell]) for a,ell,u in bb))]
     for g in G:
      terms.append(mm(XOR(sc(u,AA[a][ell]) for a,ell,u in g),
                      XOR(sc(u,BB[a][ell]) for a,ell,u in g)))
     wrong=terms.copy()
     for u,z,ell,hp,mu in E:
      pl,pr=p[u][0],p[z][1]
      bk=(pl,pr,ell,hp,c,ct[z])
      if bk not in Bank:Bank[bk]=mm(readL(pl,j,c)[ell],readR(pr,j,ct[z])[hp])
      terms.append(sc(mu,Bank[bk]))
      wrong.append(sc(mu,mm(readR(pr,j,ct[z])[hp],readL(pl,j,c)[ell])))
      stats['packed_cross_bank_reads']+=1
     out=XOR(terms)
     bad=XOR(wrong)
     for k in range(P):
      physical_sheet=(P*j+k+special)%(P*J)
      jp,kp=divmod(physical_sheet,P)
      want=XOR(mm(slot(L[lv(l),j,c][h],k),slot(Rhs[rv(r),jp,ct[i]][h],kp))
               for h in range(w))
      assert slot(out,k)==want
      stats['unpacked_ordered_exact_checks']+=1
      stats['wrong_order_scalar_mutants']+=slot(bad,k)!=want
      if j==J-1 and k==P-1 and special:
       stats['word_and_batch_wrap_checks']+=1
       wrong_rotation=XOR(mm(slot(L[lv(l),j,c][h],k),slot(Rhs[rv(r),j,ct[i]][h],0))
                          for h in range(w))
       stats['missing_wrap_mutants']+=wrong_rotation!=want
     stats['packed_outputs']+=1
assert stats['missing_wrap_mutants']>0 and stats['wrong_order_scalar_mutants']>0
result=dict(label_degree=m,base_C_dimension=7,lift_tag_degree=D,
            sheet_count=P*J,packed_slots=P,data_ring='M2(F2)',**stats)
print(result)
(rt/'RR-SUNIT-UNIFORM-PACKED-FINITE-FIELD-SEPARATION-REPLAY.json').write_text(json.dumps(result,indent=2)+'\n')
