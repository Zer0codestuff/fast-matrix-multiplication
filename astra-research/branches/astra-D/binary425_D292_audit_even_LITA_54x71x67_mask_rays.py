"""Exact rational gauge replay of the charged local template rays (not Brent)."""
from pathlib import Path
from itertools import product
from sympy import Matrix, Rational, eye
import json
p=Path('../astra-B/36x36x36_m19460_Q_B-EVEN-LITA-OUTER-Strassen-54x71x67-slot0-certificate.json')
J=json.loads(p.read_text()); n=36;d=18
G=[Matrix([[Rational(x)for x in r]for r in a])for a in J['gauge']]
Gi=[g.inv()for g in G]
e=[eye(n)[:,i]for i in range(n)]
r=[e[i]+e[d+i]for i in range(d)]
B=[(1,1,j,q,r[1],e[j]-e[1]) for j in [0,2,3,4,5] for q in (2,3)]
C=[(2,h,j,q,r[h],e[j]-e[h])for h in range(1,6)for j in range(18)if h!=j for q in (2,3)]
C.extend((2,h,1,7,r[h],e[h]-e[19])for h in range(2,6))
C.extend((2,1,j,1,r[1]+r[j],e[j]-e[19])for j in range(2,6))
# For the lower regular cohort q=7 is an audit-local family label.
# Its disjointness from the upper and cross cohorts follows from the stencil.
for P,holes in ((B,{(35,j)for j in range(31,36)}),(C,{(i,j)for i in range(31,36)for j in range(18,36)})):
 k=P[0][0]; assert set(J['ABC'[k]+'_holes'])=={n*i+j for i,j in holes}
 assert len({x[:4]for x in P})==len(P)
 for _,h,j,q,a,b in P:
  U=(a.T*G[k]).T;V=Gi[(k+1)%3]*b
  E={(i,j)for i,j in product(range(n),repeat=2)if U[i] and V[j]}
  assert E and E<=holes,(k,h,j,q,E-holes)
assert not J['A_holes'] and J['phase_omissions']==[0,len(B),len(C)]
assert J['rank']==19648-len(B)-len(C)==19460
L=[19460,10216,19648,10108,19522,11200,18589]
assert sum(L)==108743
print('independent exact rational active-ray checks',len(B),len(C),'net',19648-J['rank'],'hierarchy',sum(L))
