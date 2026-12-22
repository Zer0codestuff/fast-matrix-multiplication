#!/usr/bin/env python3
"""Balanced two-anchor cyclic trace invariants as obstructions to D887 singular limits."""
from pathlib import Path
src=Path('scout_D1188_DPS48_D887_regular_channel_rank_drop.py').read_text()
exec(src[:src.index('R=[]')])
from sympy import factor
from flint import fmpq_mat
from collections import Counter
E=[]
for a,d in enumerate(D['local_vertex_tapes']):
 q=Poly(sum(c*u**i*v**j for (i,j),c in D['denominators'][a])*d['scale'],u,v,domain=QQ)
 Basis=[f for f,k in q.factor_list()[1]]
 L=table(d,'L_channels');R=table(d,'R_channels')
 X=[[Poly(sum(x*y for x,y in zip(R[am[i]],L[am[j]])),u,v,domain=QQ)for j in range(32)]for i in range(32)]
 self=[]
 for i in range(32):
    z0,r=X[i][i].div(q*q)
    self.append(str(z0.as_expr())if not r else None)
 I=[i for i in range(32)if self[i] and self[i]!='0']
 print('vertex',a,'self traces',Counter(self),flush=True)
 M=[];labs=[]
 for i,j in combinations(I,2):
    K=X[i][j]*X[j][i]
    if K:
       M.append(K);labs.append((i,j))
 # Constants are allowed, and all nonzero diagonals through other vertices
 # must be checked before interpreting the local trace as a global invariant.
 M+=[q**4];labs.append(('constant',))
 T=[(q**4).exquo(z)for z in Basis]
 T.extend([q**4*Poly(v0,u,v,domain=QQ)for v0 in [u,v]if a!=1 or v0==u])
 K=sorted(set().union(*(dict(p.terms())for p in M+T)))
 A=[[str(p.coeff_monomial(z))for p in M+T]for z in K]
 H=fmpq_mat(A)
 X0,d0=H.rref()
 S=[]
 for j,p in enumerate(T):
    col=len(M)+j
    # Residual nonzero in rows without pivots in the source span.
    good=True
    for i in range(d0):
       c=next(k for k in range(len(M)+len(T))if X0[i,k])
       if c>=len(M) and X0[i,col]:good=False;break
    Y=None
    if good:
       Y=[]
       for i in range(d0):
           c=next(k for k in range(len(M)+len(T))if X0[i,k])
           if c<len(M) and X0[i,col]:Y.append((labs[c],str(X0[i,col])))
       ss=dict(Y)
       assert sum((M[h]*QQ.from_sympy(__import__('sympy').Rational(v0)) for h,k in enumerate(labs)if (v0:=ss.get(k))),Poly(0,u,v,domain=QQ))==p
    S.append(dict(target=(str(Basis[j].as_expr()) if j<len(Basis)else ('u'if j==len(Basis)else 'v')),is_spanned=good,combination=Y))
 print([(z['target'],z['is_spanned'])for z in S],flush=True)
 E.append(dict(vertex=a,self=self,target=S))
p0=Path('scout-D1192-DPS48-D887-balanced-trace-pole-invariants.json')
x=json.dumps(E,indent=2)+'\n';p0.write_text(x)
print(sha256(x.encode()).hexdigest())
