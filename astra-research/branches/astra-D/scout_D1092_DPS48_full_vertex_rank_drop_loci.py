#!/usr/bin/env python3
"""All channel rank-drop loci in the complete five-parameter ordinary splice."""
from pathlib import Path
from itertools import combinations
import json,hashlib
import sympy as sp
u,v,z=sp.symbols('u v z')
def run():
 p=Path('verify-D887-DPS48-five-parameter-splice.json');J=json.loads(p.read_text())
 r=J['channels_per_slot'];cuts=[0]
 for x in r:cuts.append(cuts[-1]+x)
 O=[];n=0
 for a,X in enumerate(J['local_vertex_tapes']):
  d=sum(c*u**i*v**j for (i,j),c in J['denominators'][a])
  for key in ('L_channels','R_channels'):
   V=[sp.S(0)]*256
   for (i,j),L in X[key]:
    for k,c in L:V[k]+=c*u**i*v**j
   for i in range(48):
    P=V[4*cuts[i]:4*cuts[i+1]]
    F=P if r[i]==1 else [P[b]*P[4+c]-P[c]*P[4+b]for b,c in combinations(range(4),2)]
    n+=1
    R=sp.groebner([1-z*d]+F,z,u,v,domain=sp.QQ,order='grevlex')
    if R.polys[0].as_expr()==1:continue
    W=sp.groebner([1-z*d]+F,z,u,v,domain=sp.QQ,order='lex')
    O.append(dict(vertex=a,key=key,slot=i,rank_threshold=r[i],
       basis=[str(sp.factor(q.as_expr()))for q in W.polys],equations=[str(sp.factor(f))for f in F]))
    print(O[-1],flush=True)
 O={'source_sha':hashlib.sha256(p.read_bytes()).hexdigest(),'checks':n,'rank_drop_loci':O}
 out=Path('scout-D1092-DPS48-full-vertex-rank-drop-loci.json');s=json.dumps(O,indent=2)+'\n';out.write_text(s)
 print(n,len(O['rank_drop_loci']),hashlib.sha256(s.encode()).hexdigest(),flush=True)
if __name__=='__main__':run()
