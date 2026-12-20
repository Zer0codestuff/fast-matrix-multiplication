#!/usr/bin/env python3
"""Verify four explicit cyclic identities, without the discovery elimination."""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys,json
from flint import fmpq,fmpq_mpoly_ctx
P=Path(__file__).resolve().parent
K=P.parent.parent/'rank48-public'; B=P.parent.parent.parent/'astra-B';sys.path.insert(0,str(K))
from fractional_term_graph import PATTERNS
D=json.load(open(B/'DPS48-FIVE-PARAMETER-CHART-EXACT.json'));assert D['dimension']==5 and not any(D['commutation_failures_by_C_coordinate'])
L=set(json.load(open(B/'DPS48-PARTIAL-PROJECTOR-CURVE-EXACT.json'))['partial_slots'])
PS=[[[fmpq(v) for v in R] for R in Q] for Q in json.load(open(B/'DPS48-F37-PROJECTOR-SURFACE-EXACT.json'))['projectors']]
ctx=fmpq_mpoly_ctx.get(('s','t','u','w','v'))
s,t,u,w,v=ctx.gens();zz=ctx.constant(0)
def load(R):return ctx.from_dict({(*p,0):fmpq(c) for *p,c in R})
def app(M,V):return [sum((a*b for a,b in zip(u,V) if a and b),zz) for u in M]
A,B0,C=[[[load(f) for f in Q] for Q in X] for X in D['numerators']]
for i in range(48):
 if i in L:
  A[i]=[v*x+(1-v)*y for x,y in zip(A[i],app(PS[0],A[i]))]
  B0[i]=[x+(v-1)*y for x,y in zip(B0[i],app(PS[1],B0[i]))]
 else:A[i]=[v*x for x in A[i]]
 C[i]=[C[i][4*(j%4)+j//4] for j in range(16)]
M=(A,B0,C);den=load(D['denominator'])*v;den2=den*den
assert den==v*(1-64*s*s)*(1-64*t*t)*(1-64*u*u)*(1-64*w*w)
def cycle(L0):
 ans=zz
 for idx in product(range(4),repeat=len(L0)):
  r=ctx.constant(1)
  for j,((m,i),k) in enumerate(zip(L0,idx)):
   r*=M[m][i][4*k+idx[(j+1)%len(idx)]]
   if not r:break
  if r:ans+=r
 return ans
@lru_cache(None)
def contraction(i,j,h):
 r=ctx.constant(1)
 for path in PATTERNS[h]:r*=cycle([(m,(i,j)[k]) for m,k in path])
 return r
# coefficients are ordinary integers: all displayed combinations preserve integrality.
W=(
 ('u_half',((1,0,11,2),),8*u+1,ctx.constant(2)),
 ('u_recip',((-1,1,6,2),(-1,1,22,2),(1,2,26,2),(1,2,30,2)),-32*u,64*u*u-1),
 ('s_half',((1,1,11,4),),8*s+1,ctx.constant(2)),
 ('s_recip',((1,0,12,4),(1,0,22,4),(1,2,9,4)),64*s*s-32*s-1,64*s*s-1),
)
V=[]
for key,J,N,D0 in W:
 X=sum((a*contraction(i,j,h) for a,i,j,h in J),zz)
 assert D0*X==N*den2
 V.append(dict(name=key,integral_combination=J,numerator=str(N),denominator=str(D0),required_slots=sorted({z for a,i,j,h in J for z in (i,j)})))
 print(key,'identity exact',J,'=',N,'/',D0,flush=True)
(P/'strassen_nested_five_parameter_nonlinear_obstruction_m0.json').write_text(json.dumps({'identities':V,'five_dimensional_chart':True,'arithmetic_note':'(1+x)/2 integral makes x an odd unit, then 4x/(x^2-1) has v2≤-1. Set x=8u or x=8s.'},indent=1)+'\n')
