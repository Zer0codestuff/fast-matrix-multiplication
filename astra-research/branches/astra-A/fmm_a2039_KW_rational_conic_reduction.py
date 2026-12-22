"""Exact rational 3→2 conic compression, allowing a contact exposed by
an arbitrary in-bank change of basis disjoint from the two charged terms.
"""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations,product
from fractions import Fraction as Q
import hashlib,json
from fmm_a1237_portal_native_shears import ray,brent,dump_tape
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1278_fixed_bank_krylov_six_square import coordinate_target
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1823_affine_near_block_koszul_robustness import decode
def mul(s,x):return {i:s*v for i,v in x.items()if s*v}
def plus(x,y,s=1):
 t=x.copy()
 for j,v in y.items():
  u=t.get(j,0)+s*v
  if u:t[j]=u
  else:t.pop(j,None)
 return t
def ratio(x,y):
 assert x and y
 j=min(y);z=x.get(j,0)/y[j];assert x==mul(z,y)
 return z
def row(r):
 return {j:Q(x)for j,x in enumerate(r)if Q(x)}
def load():
 for p in ['FMM-A2031-KW-153-new-ternary-lift-result-TERNARY-EXACT-0.json','FMM-A1993-KW-153-fixed-support-lift-result-TERNARY-EXACT-0.json']:
  Z=json.load(open(p))
  yield p,[[row(v)for v in t]for t in zip(*(Z[k]for k in 'uvw'))]
 for p in ['FMM-A1538-inner-sequential-v2-3-r153.json','FMM-A1538-inner-sequential-v2-2-r153.json','FMM-A1457-full-r153-core-variant-0.json']:
  yield p,read(p)[1]

def intersection(plane,B):
 D=pivots(B);x=residue(plane[0],D);y=residue(plane[1],D)
 if not x and not y:return [(1,0),(0,1),(1,1)]
 if not x:return [(1,0)]
 if not y:return [(0,1)]
 if ray(x)!=ray(y):return []
 return [(1,-ratio(x,y))]

def rank1_factor(g,a,b):
 q=next((x for x in range(2)if any(g[x])),None)
 assert q is not None
 j=next(y for y in range(2)if g[q][y])
 assert all(g[i][k]==g[i][j]*g[q][k]/g[q][j]for i,k in product(range(2),repeat=2))
 A=plus(mul(g[0][j],a[0]),a[1],g[1][j])
 B=plus(mul(g[q][0]/g[q][j],b[0]),b[1],g[q][1]/g[q][j])
 return A,B

def trial(F,h,i,j,a,b,G,ca,cb,L,R):
 # Normalize every bank a-factor to common ca, absorbing scale in h.
 ua=[F[i][a],F[j][a]];vb=[F[i][b],F[j][b]]
 w=F[i][h];alpha=Q(1);beta=ratio(F[j][h],w)
 ba=plus(mul(cb[0],vb[0]),vb[1],cb[1])
 K=coordinate_target([F[q][b]for q in G],ba)
 assert K
 t=next(i0 for i0,x in K.items()if x);p=G[t];X=F.copy()
 z0=mul(1/K[t],mul(ratio(F[p][a],L),F[p][h]))
 for ii,q in enumerate(G):
  z=mul(ratio(F[q][a],L),F[q][h]);v=F[q].copy();v[a]=L
  if q==p:v[b]=ba;v[h]=z0
  else:v[h]=plus(z,z0,-K.get(ii,0))
  X[q]=v
 delta=ca[0]*cb[0]/alpha+ca[1]*cb[1]/beta
 if not delta:return None
 gamma=-1/delta
 D=[[gamma*ca[r]*cb[s]+(alpha if r==s==0 else beta if r==s==1 else 0)for s in range(2)]for r in range(2)]
 u,v=rank1_factor(D,ua,vb)
 Y=X[p].copy();Y[a]=u;Y[b]=v;Y[h]=w
 X[p]=X[p].copy();X[p][h]=plus(z0,w,-gamma)
 X[i]=Y;X[j]=[{},{},{}]
 U=[t for t in X if all(t)]
 assert len(U)<=152 and tensor(U)==tensor(F) and brent(U)==6**6
 return U

def main():
 O=[]
 for p,F in load():
  assert len(F)==153
  D=Counter()
  for h in range(3):
   V=defaultdict(list)
   for i,x in enumerate(F):V[ray(x[h])].append(i)
   for side in range(2):
    a,b=(h+1+side)%3,(h+2-side)%3;B=defaultdict(list)
    for i,x in enumerate(F):B[ray(x[a])].append(i)
    for I in V.values():
     for i,j in combinations(I,2):
      aa=[F[i][a],F[j][a]];bb=[F[i][b],F[j][b]]
      assert ray(aa[0])!=ray(aa[1])and ray(bb[0])!=ray(bb[1])
      P=pivots(aa)
      for J in B.values():
       G=[k for k in J if k not in (i,j)]
       if not G:continue
       L=F[G[0]][a]
       if residue(L,P):continue
       D['reachable bank']+=1
       coords=coordinate_target(aa,L);ca=[coords.get(k,0)for k in range(2)]
       for cb in intersection(bb,[F[q][b]for q in G]):
        D['intersections']+=1
        Y=trial(F,h,i,j,a,b,G,ca,cb,L,None)
        if Y:
         name=f'FMM-A2039-KW-rational-conic-r{len(Y)}-EXACT.json'
         dump_tape(name,Y,{'from':p,'I':[i,j],'G':G,'h':h,'a':a,'checked':46656})
         print('EXACT',name,hashlib.sha256(Path(name).read_bytes()).hexdigest(),flush=True)
         return
  O.append(dict(source=p,counts=D));print(O[-1],flush=True)
 with Path('FMM-A2039-KW-rational-conic-pilot-result.json').open('x')as file:json.dump(O,file,indent=2)
if __name__=='__main__':main()
