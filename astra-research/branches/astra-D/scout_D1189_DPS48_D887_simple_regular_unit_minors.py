#!/usr/bin/env python3
"""Try simple localization witnesses for every nonvanishing D887 channel matrix."""
from pathlib import Path
src=Path('scout_D1188_DPS48_D887_regular_channel_rank_drop.py').read_text()
exec(src[:src.index('R=[]')])
S=[]
for a,d in enumerate(D['local_vertex_tapes']):
 Q=Poly(sum(c*u**i*v**j for (i,j),c in D['denominators'][a]),u,v,domain=QQ)
 for ky in ['L_channels','R_channels']:
    T=table(d,ky);K=[]
    for h in range(48):
       C=T[am[h]:am[h+1]]
       J=list(range(4)) if H[h]==1 else list(combinations(range(4),2))
       W=[C[0][j] for j in J]if H[h]==1 else [C[0][j]*C[1][k]-C[0][k]*C[1][j]for j,k in J]
       P=[Poly(f,u,v,domain=QQ)for f in W]
       for j,U in enumerate(P):
          if U and (Q**8).rem(U).is_zero:
             K.append(dict(h=h,r=H[h],index=J[j],p=str(U.as_expr())));break
       else:K.append(dict(h=h,r=H[h],missing_direct_witness=True))
    print(a,ky,[v['h']for v in K if 'missing_direct_witness'in v],flush=True)
    S.append(dict(vertex=a,key=ky,den=str(Q.as_expr()),rows=K))
s=json.dumps(S,indent=2)+'\n';Path('scout-D1189-DPS48-D887-simple-regular-unit-minors.json').write_text(s)
print(sha256(s.encode()).hexdigest())
