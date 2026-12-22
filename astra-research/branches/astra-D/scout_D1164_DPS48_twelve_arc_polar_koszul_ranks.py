#!/usr/bin/env python3
"""Try rigorous rank at the pole limits via Strassen commutators and Koszul flattenings."""
from pathlib import Path
src=Path('scout_D1161_DPS48_twelve_arc_polar_cluster_ranks.py').read_text()
exec(src[:src.index('Z=[]')])
from itertools import permutations,combinations
from random import Random
from math import comb
r=Random(1159)
def compress(X):
 for a in range(3):
  C=np.moveaxis(X,a,0)
  V,d=mod(C.reshape(len(C),-1).T,P).rref()
  J=[next(k for k in range(len(C))if int(V[i,k]))for i in range(d)]
  X=np.moveaxis(C[J],0,a)
 return X
def kosz(T,p):
 a,b,c=T.shape
 U=list(combinations(range(a),p));V=list(combinations(range(a),p+1));D={v:i for i,v in enumerate(V)}
 E=np.zeros((len(V)*c,len(U)*b),np.int64)
 for j,u in enumerate(U):
    for k in range(a):
      if k in u:continue
      q=D[tuple(sorted(u+(k,)))]
      E[q*c:(q+1)*c,j*b:(j+1)*b]+=(-1)**sum(t<k for t in u)*T[k].T
 r=mod(E%P,P).rank()
 return r,(r+comb(a-1,p)-1)//comb(a-1,p)
L=[]
for v in [None,-F.one,-F.unit/F.convert(2),F.one-F.unit]:
 C=[finite(T[3*j:3*j+3],v)for j in range(12)]
 X=(OO-sum(ten(m)for nu,m in C if nu>=0))%P
 X=compress(X)
 up=sum(nu<0 for nu,_ in C)
 lower=max(X.shape);H=[]
 for p0 in permutations(range(3)):
    if lower>=up:break
    Y=X.transpose(p0)
    for a in [3,5]:
       if a>Y.shape[0]:continue
       for k in range(12):
          R=np.array([[r.randrange(P)for _ in range(Y.shape[0])]for i in range(a)],np.int64)
          T0=(R@Y.reshape(Y.shape[0],-1)%P).reshape(a,Y.shape[1],Y.shape[2])
          for j in [1,2]:
            if 2*j>a:continue
            u,l=kosz(T0,j);H.append([p0,a,j,R.tolist(),u,l])
            lower=max(lower,l)
          if lower>=up:break
       if lower>=up:break
 print('Pole',v,'ranks',X.shape,'rank lower',lower,'comparison',up,flush=True)
 x=None if v is None else list(map(str,v.to_list()))
 L.append(dict(v=x,upper_assumed_products=up,lower=lower,certificates=H))
s=json.dumps(L,separators=(',',':'))+'\n';Path('scout-D1164-DPS48-twelve-arc-polar-koszul-ranks.json').write_text(s)
print(sha256(s.encode()).hexdigest())
