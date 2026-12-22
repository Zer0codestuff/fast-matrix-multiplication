#!/usr/bin/env python3
"""Rank-one exterior lattice rigidity at every ordinary D887 chart point."""
from pathlib import Path
src=Path('verify_D1194_DPS48_D887_directed_trace_divisor_valuations.py').read_text()
exec(src[:src.index('O=[]')])
from sympy import Matrix
from itertools import combinations
O=[]
for a,d in enumerate(D['local_vertex_tapes']):
 q=Poly(sum(c*u**i*v**j for (i,j),c in D['denominators'][a])*d['scale'],u,v,domain=QQ)
 Basis=[f for f,k in q.factor_list()[1]]
 def unit(h):
    if not h:return False
    for f in Basis:
       while not h.rem(f):h=h.exquo(f)
    return h.total_degree()==0
 L=[table(d,'L_channels')[am[i]]for i in range(32)]
 R=[table(d,'R_channels')[am[i]]for i in range(32)]
 V=[]
 for i,j in product(range(32),repeat=2):
    if unit(Poly(sum(x*y for x,y in zip(R[i],L[j])),u,v,domain=QQ)):
       V.append((i,j))
 U=[{j for i0,j in V if i0==i}|{i}for i in range(32)]
 for k in range(32):
    for i in range(32):
       if k in U[i]:U[i]|=U[k]
 groups=sorted(set(tuple(j for j in sorted(U[i])if i in U[j])for i in range(32)))
 print(a,'unit edge SCCs',list(map(len,groups)),flush=True)
 M=[]
 for X in (L,R):
    dets=[]
    for h in combinations(range(32),4):
       mat0=Matrix([X[i]for i in h])
       deg=Poly(mat0.det(method='domain-ge'),u,v,domain=QQ)
       if unit(deg):
          dets=[h,str(deg.as_expr())];break
    print(a,'unit determinant',dets,flush=True)
    M.append(dets)
 O.append(dict(a=a,reduced_sccs=groups,edges=V,unit_L_R_minors=M))
p=Path('verify-D1206-DPS48-D887-regular-exterior-lattice.json');s=json.dumps(O,indent=2)+'\n';p.write_text(s);print(sha256(s.encode()).hexdigest())
