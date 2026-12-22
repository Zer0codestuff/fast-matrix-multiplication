#!/usr/bin/env python3
"""Find every new matrix-ray coincidence on the balanced exterior exceptional locus."""
from itertools import combinations,product
from pathlib import Path
from flint import fmpq as Q,fmpq_poly
import numpy as np,json
from verify_D873_DPS48_full_tangent import raw
def p(x):return fmpq_poly([Q(z)for z in x])
def dets(A,B):
 for i,j in combinations(range(4),2):
  for k,l in product(range(4),repeat=2):
   yield A[i,k]*B[j,l]-A[j,k]*B[i,l]
def strip(z):
 r=p([0,1])
 while z and not z[0]:z=z//r
 return z
def main():
 E=json.loads(Path('verify-D956-DPS48-exterior-exceptional-divisor.json').read_bytes())['axes']
 T,_,_=raw();T=T[:32].reshape(32,3,4,4).astype(np.int64)
 J0=[];results=[]
 for a in range(3):
  ww=np.empty((32,4,4),object)
  for t,L in enumerate(E[a]['slot_limits']):
    for j,u in enumerate(L['num']):ww[t].flat[j]=p(u)
  C=[]
  for s in (0,1):
   U=T[:,a] if not s else T[:,(a-1)%3].swapaxes(-1,-2)
   V=ww if not s else ww.swapaxes(-1,-2)
   old=[];all=[];special=[]
   for i,j in combinations(range(32),2):
    orig=not any(dets(U[i],U[j]))
    d=fmpq_poly()
    for w in dets(V[i],V[j]):
      if w:d=d.gcd(strip(w))
      if d and d.degree()==0:break
    if orig:old.append([i,j]);assert not d
    if not d:all.append([i,j])
    elif d.degree()>0:special.append([i,j,list(map(str,d.coeffs()))])
   print(a,s,'old',len(old),'uniform',len(all),'exceptional new',special,flush=True)
   C.append(dict(old=old,uniform=all,special=special))
  J0.append(C)
 def supports(a,s):
    L=J0[a][s]
    return set(map(tuple,L['uniform']))|{(i,j)for i,j,_ in L['special']}
 for a in range(3):
   V=supports(a,0)&supports((a+1)%3,1)
   results.append(sorted(map(list,V)))
   print('new possible complete factor coincidence axis',a,results[-1],flush=True)
 S=dict(vertices=J0,all_possible_complete_factor_coincidences=results)
 Path('verify-D1027-DPS48-exterior-boundary-coincidences.json').write_text(json.dumps(S,indent=2)+'\n')
if __name__=='__main__':main()
