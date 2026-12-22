#!/usr/bin/env python3
"""Try unit monomial determinants/sums of two minors; record exceptional characteristics."""
from pathlib import Path
from itertools import combinations
import sympy as sp,json,hashlib
x,y,z=sp.symbols('x y z')
P=Path('verify-D1069-DPS48-independent-vertex-integral-laurent.json')
D=json.loads(P.read_bytes())['slot_factors'];O=[];kept=0;bad=[]
for a in range(3):
 b=(a+1)%3
 unitset={x,y}
 if a!=1:unitset.add(x-1)
 if b!=1:unitset.add(y-1)
 def unit(f):
  if not f:return None
  c,ks=sp.factor_list(f)
  if any(k not in unitset for k,e in ks):return None
  return abs(c)
 G=x*y*(x-1 if a!=1 else 1)*(y-1 if b!=1 else 1)
 V=[[sum(k*x**j[a]*y**j[b]for j,k in c)for _,c in S[a]]for S in D]
 for i,j in combinations(range(48),2):
  U,W=V[i],V[j]
  F=list(dict.fromkeys(sp.expand(U[k]*W[l]-U[l]*W[k])for k,l in combinations(range(16),2)if U[k] and W[l]or U[l]and W[k]))
  H=[f for f in F if f]
  Z=[(0,m,-1,unit(f))for m,f in enumerate(H)]
  good=next((v for v in Z if v[-1]==1),None)
  if good is None:
   for m,n in combinations(range(len(H)),2):
    if any((u:=unit(H[m]+e*H[n]))==1 for e in (1,-1)):
     good=(e,m,n,1);break
  if good is None:
   z0=sp.groebner([1-z*G]+H,z,x,y,modulus=2,order='grevlex')
   if z0.polys[0].as_expr()!=1:
    z0=sp.groebner([1-z*G]+H,z,x,y,modulus=2,order='lex')
    O.append(dict(axis=a,slots=[i,j],mod2=[str(f.as_expr())for f in z0.polys]))
    print(O[-1],flush=True)
   bad.append((a,i,j,len(H),str(z0.polys[0].as_expr())))
  else:kept+=1
out=Path('scout-D1095-DPS48-leg-pair-mod2-ray-loci.json')
q=json.dumps(dict(source_sha=hashlib.sha256(P.read_bytes()).hexdigest(),integer_simple_units=kept,
                 not_immediate_units=bad,all_f2_collision_loci=O),indent=2)+'\n';out.write_text(q)
print('unit cert count',kept,'F2 bad',len(O),hashlib.sha256(q.encode()).hexdigest())
