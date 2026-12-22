#!/usr/bin/env python3
"""Find a coordinate embedding protecting the 27 zero packet from classical MM tangents."""
from pathlib import Path
from itertools import product
import json
from z3 import Solver,Distinct,Int,sat
P=Path(__file__).parent
import sys
opt=sys.argv[1] if len(sys.argv)>1 else 'Fano'
D=json.loads((P/'fano_zero_packet_certificate_result.json').read_text())
if opt=='Fano':
 T=D['Fano_terms'];dims=D['Fano']['shape'];A=D['Fano_profile']
else:
 D2=json.loads((P/'dual_fano_short_packet_result.json').read_text())
 T=D2['terms'];dims=D2['shape'];A=D2['functional_columns']
support=[(i,j,j) for j,a in enumerate(A) for i in range(dims[0]) if a>>i&1]
def bit(x,t):return x>>t&1

graphs=[sorted({(w[i],w[(i+1)%3]) for w in support}) for i in range(3)]
def test(n):
 X=[[(Int('x_%s_%s'%(i,j)),Int('y_%s_%s'%(i,j))) for j in range(d)] for i,d in enumerate(dims)]
 S=Solver();S.set(timeout=15000)
 for L in X:
  S.add(Distinct(*[n*x+y for x,y in L]))
  for x,y in L:S.add(x>=0,x<n,y>=0,y<n)
 S.add(X[0][0][0]==0,X[0][0][1]==0,X[1][0][1]==0)
 for i,G in enumerate(graphs):
  for x,y in G:S.add(X[i][x][1]!=X[(i+1)%3][y][0])
 r=S.check()
 print(n,str(r),[len(G) for G in graphs],flush=True)
 if r!=sat:return None
 M=S.model()
 return [[(M[x].as_long()*n+M[y].as_long()) for x,y in J] for J in X]
for n in (3,4,5,6):
 E=test(n)
 if E is None:continue
 F=[]
 for t in T:F.append([sum(1<<j for i,j in enumerate(ax) if bit(v,i)) for v,ax in zip(t,E)])
 def atom(a,b,c):
  x=y=0
  for i in range(n*n):
   if bit(a,i):
    for j in range(n*n):
     if bit(b,j):x|=c<<((n*n)*(n*n*i+j))
  return x
 phi=sum(1<<((n*n)*(n*n*E[0][a]+E[1][b])+E[2][c]) for a,b,c in support)
 def c(z):return (phi&z).bit_count()%2
 def v(z):return atom(*z)
 X=[(1<<(n*i+j),1<<(n*j+k),1<<(n*k+i)) for i,j,k in product(range(n),repeat=3)]
 for t in X+list(map(tuple,F)):
  for k in range(3):
   for j in range(n*n):
    assert not c(v(t[:k]+(1<<j,)+t[k+1:]))
 Z=0;h=0
 for t in F:
  u=v(t);h^=Z&u;Z^=u
 assert not Z and c(h)
 assert not any(c(v(t)) for t in X)
 Dv=dict(n=n,axes=E,zero_packet_terms=len(F),native_terms=len(X),total=len(X)+len(F),binary_coefficients=(n*n)**3,terms=F,phi_positions=support)
 (P/f'zero_packet_28_{opt}_embed_small_mm_result.json').write_text(json.dumps(Dv,indent=2)+'\n')
 print(json.dumps({k:v for k,v in Dv.items() if k not in ('terms','phi_positions')}),flush=True)
 break
