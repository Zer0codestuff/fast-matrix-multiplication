#!/usr/bin/env python3
"""All regular rank-drop parameters of the D887 separated five-parameter channel family."""
from sympy import symbols,groebner,Poly,QQ
from pathlib import Path
from itertools import combinations,product
from hashlib import sha256
import json
u,v,z=symbols('u v z')
p=Path('verify-D887-DPS48-five-parameter-splice.json')
D=json.loads(p.read_bytes())
H=D['channels_per_slot']
am=[0]
for h in H:am.append(am[-1]+h)
def table(z0,key):
 X=[0]*(am[-1]*4)
 for (i,j),L in z0[key]:
   for k,x in L:X[k]+=x*u**i*v**j
 return [X[i:i+4]for i in range(0,len(X),4)]
R=[]
for a,d in enumerate(D['local_vertex_tapes']):
 Q=sum(c*u**i*v**j for (i,j),c in D['denominators'][a])
 for ky in ['L_channels','R_channels']:
    T=table(d,ky);K=[]
    for h in range(48):
       C=T[am[h]:am[h+1]]
       if H[h]==1:P=C[0]
       else:
          assert H[h]==2
          P=[C[0][j]*C[1][k]-C[0][k]*C[1][j]for j,k in combinations(range(4),2)]
       S=groebner(P+[Q*z-1],z,u,v,domain=QQ,order='grevlex')
       if list(S)!=[1]:
          G=groebner(P+[Q*z-1],z,u,v,domain=QQ,order='lex')
          K.append(dict(h=h,r=H[h],ideal=list(map(str,G)),zero_dimensional=G.is_zero_dimensional))
    print(a,ky,K,flush=True)
    R.append(dict(vertex=a,key=ky,rank_deficient_regular=K))
s=json.dumps(dict(source_pin=sha256(p.read_bytes()).hexdigest(),local_regular_drop_model=R),indent=2)+'\n';Path('scout-D1188-DPS48-D887-regular-channel-rank-drop.json').write_text(s)
print(sha256(s.encode()).hexdigest())
