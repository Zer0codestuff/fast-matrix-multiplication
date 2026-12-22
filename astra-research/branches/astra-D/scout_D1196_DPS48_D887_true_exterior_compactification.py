#!/usr/bin/env python3
"""Compact pole guards on all true D887 rational chart boundaries."""
from pathlib import Path
src=Path('verify_D1194_DPS48_D887_directed_trace_divisor_valuations.py').read_text()
exec(src[:src.index('O=[]')])
from sympy import factor,cancel
S=[]
for a in [0,2]:
  d=D['local_vertex_tapes'][a];q=Poly(sum(c*u**i*v**j for (i,j),c in D['denominators'][a])*d['scale'],u,v,domain=QQ)
  L=table(d,'L_channels');R=table(d,'R_channels')
  X=[[Poly(sum(x*y for x,y in zip(R[am[i]],L[am[j]])),u,v,domain=QQ)for j in range(32)]for i in range(32)]
  g=Poly(u+2*v+1,u,v,domain=QQ);data=[]
  for i,j in combinations(range(32),2):
     Y=X[i][j]*X[j][i]
     if not Y:continue
     Y=cancel(Y.as_expr()/q.as_expr()**4)
     f,r=Y.as_numer_denom()
     P0=Poly(r,u,v,domain=QQ)
     if not P0.rem(g):
        f0=Poly(f.subs(v,-(u+1)/2),u,domain=QQ)
        data.append(dict(pair=(i,j),test='g',invariant=str(factor(Y)),restricted_numer=str(f0.as_expr())))
     A0=Poly(f,v);B0=Poly(r,v)
     if A0.degree()>B0.degree():
        data.append(dict(pair=(i,j),test='vinf',invariant=str(factor(Y)),lead=str(factor(A0.LC())),order=int(B0.degree()-A0.degree())))
  print(a,'true-g products',len([x for x in data if x['test']=='g']),
         'v-infinity products',len([x for x in data if x['test']=='vinf']),flush=True)
  for key in ['g','vinf']:
     Z=[x for x in data if x['test']==key]
     zz='restricted_numer'if key=='g'else'lead'
     w=Poly(0,u,domain=QQ)
     # common factors in the leading coefficients can only prevent this certificate
     # if they survive even after the already isolated reciprocal u+1 and u-2v±1.
     for z in Z:
       w=w.gcd(Poly(z[zz],u,domain=QQ))
     print(a,key,'gcd layers',w.as_expr(),flush=True)
  S.append(dict(a=a,guards=data))
x=json.dumps(S,indent=2)+'\n';p=Path('scout-D1196-DPS48-D887-true-exterior-compactification-guards.json');p.write_text(x)
print(sha256(x.encode()).hexdigest())
