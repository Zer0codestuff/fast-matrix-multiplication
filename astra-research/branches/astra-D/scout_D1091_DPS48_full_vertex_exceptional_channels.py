#!/usr/bin/env python3
"""All quadratic exceptional-unit spectra x,y at the two free DPS48 splice vertices."""
from pathlib import Path
from itertools import product,combinations
import json,hashlib
import sympy as sp
from sympy import QQ,Poly
z=sp.Symbol('z')
def run():
 fn=Path('verify-D887-DPS48-five-parameter-splice.json');J=json.loads(fn.read_text())
 r=J['channels_per_slot'];cuts=[0]
 for x in r:cuts.append(cuts[-1]+x)
 O=[];n=0;bad=0;QQF=[]
 for a,b in [(1,-1),(1,1)]:
  F=QQ.alg_field_from_poly(Poly(z*z-a*z+b,z),alias='w')
  w=F.unit;o=F.one
  cand=[w,-w,w-o,o-w,w+o,2*o-w]if b==-1 else [w,o-w]
  def ex(c,u,v):return sum((F.convert(zz)*u**i*v**j for (i,j),zz in c),F.zero)
  def parse(key,u,v,d,V):
    A=[F.zero]*256
    for (i,j),L in V[key]:
     K=u**i*v**j/d
     for k,c in L:A[k]+=F.convert(c)*K
    return [A[i:i+4]for i in range(0,256,4)]
  def rank(U):
    if not any(any(R) for R in U):return 0
    if len(U)==1:return 1
    return 2 if any(U[0][i]*U[1][j]-U[0][j]*U[1][i]for i,j in combinations(range(4),2))else 1
  for a,V in enumerate(J['local_vertex_tapes']):
   C=list(product(cand,cand))if a!=1 else [(x,o/x)for x in [*cand, -o, o]]
   for x,y in C:
    if a==0:
     beta=(y+o)/(y-o);Z=-(beta+o)/x-o
     u=(Z+beta)/F.convert(2);v=(Z-beta)/F.convert(4)
    elif a==1:u=-o-x;v=F.zero
    else:
     beta=(y+o)/(y-o);u=y*(o-x)/(y-o)-o;v=(u-beta)/F.convert(2)
    d=ex(J['denominators'][a],u,v)*F.convert(V['scale'])
    k=(b,a,str(F.to_sympy(x)),str(F.to_sympy(y)))
    if not d:bad+=1;print('pole',k,flush=True);continue
    U,RR=parse('L_channels',u,v,d,V),parse('R_channels',u,v,d,V)
    n+=1
    Q0=[(i,rank(U[cuts[i]:cuts[i+1]]),rank(RR[cuts[i]:cuts[i+1]]))for i in range(48)]
    Q1=[w for w in Q0 if w[1]!=r[w[0]]or w[2]!=r[w[0]]]
    if Q1:
     O.append((k,Q1))
     print(k,Q1,flush=True)
 f=Path('scout-D1091-DPS48-full-vertex-exceptional-channel-ranks.json')
 s=json.dumps(dict(source_sha=hashlib.sha256(fn.read_bytes()).hexdigest(),native_cases=n,poles=bad,singular_cases=O),indent=2)+'\n'
 f.write_text(s);print('full samples',n,'poles',bad,'rank deficient',len(O),hashlib.sha256(s.encode()).hexdigest(),flush=True)
if __name__=='__main__':run()
