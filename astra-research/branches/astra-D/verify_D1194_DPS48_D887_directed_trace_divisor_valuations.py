#!/usr/bin/env python3
"""Directed trace cycle valuations along each D887 forbidden divisor."""
from pathlib import Path
src=Path('scout_D1188_DPS48_D887_regular_channel_rank_drop.py').read_text()
exec(src[:src.index('R=[]')])
from collections import Counter
O=[]
for a,d in enumerate(D['local_vertex_tapes']):
 q=Poly(sum(c*u**i*v**j for (i,j),c in D['denominators'][a])*d['scale'],u,v,domain=QQ)
 Basis=q.factor_list()[1]
 L=table(d,'L_channels');R=table(d,'R_channels')
 X=[[Poly(sum(x*y for x,y in zip(R[am[i]],L[am[j]])),u,v,domain=QQ)for j in range(32)]for i in range(32)]
 for f,pw in Basis:
    def ord0(g):
       k=0
       while True:
          z,r=g.div(f)
          if r:return k
          k+=1;g=z
    V=[(i,j,ord0(X[i][j])-2*pw)for i,j in product(range(32),repeat=2)if X[i][j]]
    s=[0]*32;pred=[None]*32;h=[]
    for n in range(32):
       h=[]
       for i,j,z in V:
          if s[j]>s[i]+z:s[j]=s[i]+z;pred[j]=(i,z);h.append(j)
       if not h:break
    z0=str(f.as_expr())
    if not h:
       assert all(z+s[i]-s[j]>=0 for i,j,z in V)
       print(a,z0,'all cyclic trace products regular',flush=True)
       O.append(dict(a=a,f=z0,edge_weight_counts=dict(Counter(z for i,j,z in V)),one_potential=s))
    else:
       j=h[-1]
       for _ in range(32):j=pred[j][0]
       k=j;H=[]
       while True:
          i,z=pred[j];H.append((i,j,z));j=i
          if j==k:break
       assert sum(z for i,j,z in H)<0
       print(a,z0,'negative pole cycle',H,flush=True)
       O.append(dict(a=a,f=z0,edge_weight_counts=dict(Counter(z for i,j,z in V)),pole_cycle=H))
s=json.dumps(O,indent=2)+'\n';Path('verify-D1194-DPS48-D887-directed-trace-divisor-valuations.json').write_text(s)
print(sha256(s.encode()).hexdigest())
