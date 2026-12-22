#!/usr/bin/env python3
"""Construct explicit one-sided-inverse certificates for all D887 local channels."""
from pathlib import Path
src=Path('scout_D1189_DPS48_D887_simple_regular_unit_minors.py').read_text()
exec(src[:src.index('S=[]')])
from sympy import gcdex
N=[];two=[]
for a,d in enumerate(D['local_vertex_tapes']):
 Q=Poly(sum(c*u**i*v**j for (i,j),c in D['denominators'][a]),u,v,domain=QQ)
 for ky in ['L_channels','R_channels']:
    T=table(d,ky)
    for h in range(48):
       C=T[am[h]:am[h+1]]
       J=list(range(4)) if H[h]==1 else list(combinations(range(4),2))
       W=[C[0][j] for j in J]if H[h]==1 else [C[0][j]*C[1][k]-C[0][k]*C[1][j]for j,k in J]
       P=[Poly(f,u,v,domain=QQ)for f in W]
       for j,U in enumerate(P):
          if U:
             q,r=(Q**8).div(U)
             if not r:
                assert (q*U-Q**8).is_zero,(a,ky,h,U.as_expr(),q.as_expr(),r.as_expr(),(q*U-Q**8).as_expr())
                N.append(dict(vertex=a,key=ky,h=h,minor=J[j],p=str(U.as_expr()),quotient=str(q.as_expr()),den=str(Q.as_expr())))
                break
       else:
          assert a==1 and h in (3,6,8,30)
          A=[Poly(P[i].as_expr(),u,domain=QQ)for i in range(len(P))]
          Dq=Poly(Q.as_expr(),u,domain=QQ)
          c=[Poly(0,u,domain=QQ)for _ in range(len(P))]
          g=Poly(0,u,domain=QQ)
          for j,U in enumerate(A):
             if not U:continue
             if not g:g=U;c[j]=Poly(1,u,domain=QQ);continue
             G0,G1,V=g.gcdex(U);g=V
             c=[v*G0 for v in c];c[j]+=G1
          v,r=(Dq**8).div(g);assert not r
          c=[j*v for j in c]
          assert sum((j*k for j,k in zip(c,A)),Poly(0,u,domain=QQ))==Dq**8
          two.append(dict(vertex=a,key=ky,h=h,p=list(map(lambda x:str(x.as_expr()),A)),
                          weight=list(map(lambda x:str(x.as_expr()),c)),target=str((Dq**8).as_expr())))
assert len(N)==284 and len(two)==4
s=json.dumps(dict(source_pin=sha256(p.read_bytes()).hexdigest(),simple=N,bezout_two=two),separators=(',',':'))+'\n';p=Path('verify-D1191-DPS48-D887-regular-channel-inverses.json');p.write_text(s)
print(len(N),len(two),sha256(s.encode()).hexdigest())
