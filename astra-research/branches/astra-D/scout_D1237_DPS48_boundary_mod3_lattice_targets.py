#!/usr/bin/env python3
"""Reduced even targets after local odd-space lattice gauges."""
from pathlib import Path
src=Path('scout_D1235_DPS48_boundary_normalized_even_mod3.py').read_text()
exec(src[:src.index('for x in T.flat:')])
from math import gcd,lcm
from functools import reduce
from itertools import product
p=3
S=[[[1,0],[0,1]]]+[[[1,s],[0,p]]for s in range(p)]+[[[0,1],[p,0]]]
O={}
for I in product(range(len(S)),repeat=3):
 W=T.copy()
 for a in range(3):
    b,c=[i for i in range(3)if i!=a]
    Z=np.kron(np.array(S[I[b]],object),np.array(S[I[c]],object))
    W=np.moveaxis((Z@np.moveaxis(W,a,0).reshape(4,16)).reshape(4,4,4),0,a)
 q=list(map(lambda x:Fraction(str(x)),W.ravel()));dc=lcm(*(x.denominator for x in q))
 a=[int(x*dc)for x in q];c=reduce(gcd,a);n=1
 while c%p==0:c//=p;n*=p
 a=[(t//n)*pow(dc,-1,p)%p for t in a]
 if tuple(a)not in O:O[tuple(a)]=(list(I),n)
print(len(O))
for a in O:print(' '.join(map(str,a)))
p=Path('scout-D1237-DPS48-boundary-mod3-lattice-targets.json')
p.write_text(json.dumps([dict(palette=s,common_divisor=c,coefficients=a)for a,(s,c) in O.items()],indent=2)+'\n')
