#!/usr/bin/env python3
"""Replay whole-atom invariance under the three Möbius involutions."""
from pathlib import Path
from flint import fmpq,fmpq_poly
from itertools import product
import json,hashlib

def main():
 P=Path('verify-D901-DPS48-core-rational-uniformization.json');z=json.loads(P.read_bytes())
 J=Path('verify-D911-DPS48-core-endpoint-multiset.json');j=json.loads(J.read_bytes())
 A={}
 for L in z['factors']:
  a=L['axis'];i=L['slot']
  A[i,a]=([fmpq_poly(list(map(fmpq,s)))for s in L['numerators']],fmpq_poly(list(map(fmpq,L['denominator']))))
 maps=[(-1,-1,-1,1),( -1,1,1,1),(0,-1,1,0)] # (t+1)/(t−1); (1−t)/(1+t); −1/t
 mons=[]
 for (e,p),(a,b,c,d) in zip(j['permutations'][1:],maps):
  u=fmpq_poly([b,a]);v=fmpq_poly([d,c])
  def tr(F,n):
   return sum(F[k]*u**k*v**(n-k)for k in range(min(n,F.degree())+1))
  count=0
  for i in range(32,48):
   an=fmpq_poly([1]);ad=an
   for k in range(3):
    U,b0=A[i,k];V,b1=A[p[i],k]
    n=max([b1.degree(),*(f.degree()for f in V)])
    b1=tr(b1,n);V=[tr(f,n)for f in V]
    t0=next(i for i,v in enumerate(V)if v)
    assert U[t0]
    assert all(f*V[t0]==h*U[t0]for f,h in zip(U,V));count+=16
    an*=U[t0]*b1;ad*=V[t0]*b0
   assert an==ad
  mons.append(dict(endpoint=e,mobius=[a,b,c,d],core_projective_count=count,whole_atom_count=16))
 doc=dict(arc_sha=hashlib.sha256(P.read_bytes()).hexdigest(),endpoint_sha=hashlib.sha256(J.read_bytes()).hexdigest(),exact=mons,
          group='Klein four, identity plus three pairwise commuting involutions')
 st=json.dumps(doc,indent=2)+'\n';Path('replay-D912-DPS48-core-deck-transformations.json').write_text(st)
 print(hashlib.sha256(st.encode()).hexdigest(),doc)
if __name__=='__main__':main()
