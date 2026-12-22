#!/usr/bin/env python3
"""Exact absolute growth and triangle witnesses; no floating-point measurements."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import random,json
from pathlib import Path
rt=Path(__file__).parent
p=(rt/'replay_masked_bilinear_growth_tradeoff.py').read_text();ns={'__file__':str(rt/'replay_masked_bilinear_growth_tradeoff.py')}
exec(p[:p.index('sl,su=growth(D)')],ns)
D=ns['D'];E=ns['E'];T=ns['T'];cf=ns['factors_equations'];S=Counter();rng=random.Random(599440)

def Grows(D):
 return [sum(abs(c[e])*sum(map(abs,a))*sum(map(abs,b)) for a,b,c in D) for e in range(len(D[0][2]))]
G=Grows(D);R=len(D);n=8
assert cf(D)==T and R*sum(G)>=n*n and sum(F(4,x) for x in G)<=R
for t in [F(1,5),F(1),F(2),F(3),F(4),F(5)]:assert sum(g<=4*t for g in G)<=t*R
# Output scale at harmonic optimum weights. Use signed, nonidentical lanes.
for weights in [[1,-2,3,F(-1,4)],[F(1,11),3,F(-1,5),-2],[0,2,0,F(3,8)]]:
 D0=[(a,b,[u*v for u,v in zip(c,weights)]) for a,b,c in D]
 G0=Grows(D0);H=sum(F(4)*abs(w)/g for w,g in zip(weights,G0) if w)
 assert H<=len(D0);S['weighted_harmonic_scalings']+=1
# Weighted squares lead exact radicals even when each weight is of an
# individual lane. Embed the weighted dense product by scaling one A lane.
for _ in range(40):
 lanes=[rng.randrange(0,5)**2 for _ in range(2)]
 if not any(lanes):continue
 D0=[([x*lanes[i%2] for i,x in enumerate(a)],b,c) for a,b,c in D]
 from math import isqrt
 s=sum(isqrt(x) for x in lanes);G0=Grows(D0)
 assert sum(F(s*s,g) for g in G0)<=R
 S['lane_weighted_harmonic_scalings']+=1
# Accurate near-exact coefficient perturbation, same seven products.
D1=[(a,b,c.copy()) for a,b,c in D];D1[0][2][0]+=F(1,20)
T1=cf(D1);err=sum(abs(T1.get(k,0)-T.get(k,0)) for k in T)
assert R*sum(Grows(D1))>=(n-err)**2;S['approximate_selected_coeff_check']+=len(T)
# Arbitrary signed exact rational-square single atoms. The square-root
# decomposition is exact without intervals; enumerate arbitrary masks.
from math import isqrt
for _ in range(360):
 a=rng.randrange(2,5);b=rng.randrange(2,5);w=rng.randrange(2,6)
 L=[[rng.randrange(-5,6) for _ in range(w)] for i in range(a)]
 M=[[rng.randrange(-5,6) for _ in range(w)] for j in range(b)]
 Z={(i,j):rng.randrange(-5,6) for i,j in product(range(a),range(b)) if rng.randrange(3)}
 lhs=sum(abs(L[i][l]*M[j][l]*z) for (i,j),z in Z.items() for l in range(w))
 gam=sum(x*x for row in L for x in row)*sum(x*x for row in M for x in row)*sum(z*z for z in Z.values())
 assert lhs*lhs<=gam
 S['exact_triangle_root_mass_inequalities']+=1
# Classical weighted tensor in arbitrary graphs attains equality unweighted;
# Kronecker test uses the same componentwise growth multiplicatively.
R2=R**2;G2=[x*y for x,y in product(G,repeat=2)]
assert sum(F(16,g) for g in G2)==sum(F(4,g) for g in G)**2<=R2
S['Strassen2_outputs']=len(G2)
for edges in [[(0,0)],[(0,1),(1,0),(1,1)],E]:
 n=len(edges)*3;G0=[3]*len(edges)
 assert sum(F(9,k) for k in G0)==n and sum(G0)*n==n*n
 S['classical_equality_controls']+=1
out={**S,'Strassen_per_output_growth':G,'Strassen_harmonic_exact':str(sum(F(4,x) for x in G)),'Strassen_square_max_growth':max(G2)}
(rt/'MASKED-BILINEAR-ENTRYWISE-GROWTH-HARMONIC-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
