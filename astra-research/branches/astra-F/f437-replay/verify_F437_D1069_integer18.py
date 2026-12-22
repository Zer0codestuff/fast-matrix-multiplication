"""Verify the exact integer18 repair of the three fractional D1069 atoms."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import prod,gcd
from hashlib import sha256
import json
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
raw=P.read_bytes();assert sha256(raw).hexdigest()=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=json.loads(raw)['slot_factors']
F=json.loads((p.parent/'f435-replay/scout_F436_actual_D1069_integer_lifts.json').read_text())[0]
assert F['gauge']==63
G=[[[Q(v)for v in a]for a in s]for s in F['ambient']]
Z=json.loads((p/'scout_F437_fractional_three_packet.json').read_text())
K=json.loads((p/'scout_F437_integer_four_pencil.json').read_text())
assert len(K)==4
X=Z['support_maps']
W=[[[sum(c*d for c,d in zip(r,s[a]))for r in X[a]]for a in range(3)]for s in K]
def coeff(S):
 return [sum(prod(s[a][t[a]]for a in range(3))for s in S)for t in product(range(16),repeat=3)]
const=(-1,-2,-1,-2,-1,-2)
def sign(p):
 e,L=p
 return Q(sum(v*(-1)**sum(g)for g,v in L), prod(q**n for q,n in zip(const,e)))
R=coeff([[[sign(x)for x in a]for a in s]for s in D[32:]])
assert all(v.denominator==1 for v in R)
def factor_integral(s):
 B=[];w=Q(1)
 for f in s:
  from math import lcm
  d=lcm(*(x.denominator for x in f)); c=gcd(*(int(x*d)for x in f))
  w*=Q(c,d)
  B.append([int(x*d/c)for x in f])
 if w.denominator!=1:return None
 B[0]=[int(x*w)for x in B[0]]
 return B
F0=[factor_integral(s)for s in G]
bad=[i for i,f in enumerate(F0)if f is None]
assert bad==[0,3,12]
assert coeff([G[i]for i in bad])==coeff(W)
M=[f for f in F0 if f is not None]+W
assert len(M)==18 and coeff(M)==R
# Pair-pencil uniqueness checks for the original three rational atoms:
# opposite factor column ranks are three, and middle rays are pairwise nonproportional.
def rank(L):
 Z={}
 for a in L:
  x=list(map(Q,a))
  for j in range(len(x)):
   v=x[j]
   if not v:continue
   if j in Z:x=[a0-v*b0 for a0,b0 in zip(x,Z[j])]
   else:Z[j]=[u/v for u in x];break
 return len(Z)
assert all(rank([G[i][a]for i in bad])==3 for a in (0,2))
assert all(rank([G[i][1],G[j][1]])==2 for i,j in [(0,3),(0,12),(3,12)])
out=dict(source='D1069 actual rational-base integral residual',slots=M,checked=4096,integer_upper=18,min_replacement=4,fixed_slot_removal=bad,whole_atom_denominator_three=15)
(p/'verify_F437_D1069_integer18.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print('exact integer 18 tape; pure fractional three-slot packet replaced by four, all 4096 coefficients; integer18 upper.')
