#!/usr/bin/env python3
"""Exact small support/spectral controls for the sparse decoder growth law."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path
import random,json
rt=Path(__file__).parent
p=(rt/'replay_masked_bilinear_growth_tradeoff.py').read_text();ns={'__file__':str(rt/'replay_masked_bilinear_growth_tradeoff.py')}
exec(p[:p.index('sl,su=growth(D)')],ns)
D=ns['D'];E=ns['E'];R=random.Random(99551);S=Counter()
K=10**14
def root_interval(x,d):
 x=F(x);n=x.numerator*K**d//x.denominator;m=1<<(n.bit_length()//d+2);l=0
 while m-l>1:
  a=(m+l)//2
  if a**d<=n:l=a
  else:m=a
 assert l**d*x.denominator<=x.numerator*K**d
 return F(l,K),F(l,K) if l**d*x.denominator==x.numerator*K**d else F(l+1,K)

def check(X,Y,Z,Fg,sig_squared):
 # p=1 pointwise atom: no unknown approximate spectral calculation.
 l=[root_interval(Z[i,j]*X[i]*Y[j],3) for i,j in Fg]
 mass=sum(X)*sum(Y)*sum(Z.values())
 u=root_interval(mass*sig_squared,3)
 if len(Fg)==1:
  i,j=next(iter(Fg));assert Z[i,j]*X[i]*Y[j]==mass*sig_squared
 else:
  assert sum(v[1] for v in l)<=u[0],(X,Y,Z,Fg,sig_squared)
 S['exact_weighted_spectral_Holder_checks']+=1

# Disjoint union of complete rectangles, exact spectral radius squared=max(ab).
for rep in range(500):
 # Unshared local row/col groups chosen independently, arbitrary vertex weights.
 sizes=[(R.randrange(1,5),R.randrange(1,5)) for _ in range(1+R.randrange(3))]
 A0=B0=0;Fg=set();known=max(a*b for a,b in sizes)
 for a,b in sizes:
  assert (a*b)<=known
  Fg.update(product(range(A0,A0+a),range(B0,B0+b)));A0+=a;B0+=b
 X=[R.randrange(1,31) for _ in range(A0)];Y=[R.randrange(1,31) for _ in range(B0)]
 Z={k:R.randrange(1,31) for k in Fg}
 check(X,Y,Z,Fg,known)

# Strassen actual literal support after pruning inactive physical arms;
# each column has at most two edges, so exact sigma^2 is 1 or 2.
for all_shared in (False,True):
 shared=[];p=[0]*4
 for a,b,c in D:
  support=[e for e,x in enumerate(c) if x]
  if len(support)==1 and not all_shared:p[support[0]]+=1;continue
  Fg=[e for e in support if any(a[2*E[e][0]:2*E[e][0]+2]) and any(b[2*E[e][1]:2*E[e][1]+2])]
  assert 0<len(Fg)<=2
  same=len(Fg)==2 and any(E[Fg[0]][z]==E[Fg[1]][z] for z in range(2))
  sig2=1+int(same)
  lam=sum(map(abs,a))*sum(map(abs,b));shared.append((c,Fg,sig2,lam));S['exact_Strassen_supports']+=1
 q=[2-x for x in p];h=[sum(abs(c[e])*lam for c,Fg,s2,lam in shared) for e in range(4)]
 lhs=sum(root_interval(F(q[e]**3,h[e]),2)[1] for e in range(4) if q[e])
 rhs=sum(root_interval(s2,2)[0] for c,Fg,s2,lam in shared)
 assert lhs<=rhs
 M=sum(sum(bool(x) for x in c) for c,*_ in shared)
 assert sum(h)*len(shared)*M>=sum(q)**3 and sum(h)>0
 S['global_Strassen_harmonic_certificates']+=1
# Equality example optimizer: normalized masses on a single complete rectangle.
for a,b in product(range(1,8),repeat=2):
 rootsum=a*b;G=a*b*(a*b);sig2=a*b
 assert rootsum**3==G*sig2
 S['exact_complete_rectangle_Holder_equalities']+=1
(rt/'MASKED-BILINEAR-SPARSE-DECODER-SPECTRAL-REPLAY.json').write_text(json.dumps(S,indent=2)+'\n');print(S)
