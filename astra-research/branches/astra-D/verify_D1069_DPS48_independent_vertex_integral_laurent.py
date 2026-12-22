#!/usr/bin/env python3
"""Replay the three-independent-vertex integral Laurent identity, no specializations."""
import json,hashlib
from pathlib import Path
from itertools import product
from flint import fmpz_mpoly_ctx
def main():
 P=Path('scout-D1065-DPS48-independent-vertex-arithmetic-tape.json');X=json.loads(P.read_text())
 ctx=fmpz_mpoly_ctx.get(('t0','t1','t2'),'lex')
 t=ctx.gens();q=tuple(x-1 for x in t);zero=ctx.constant(0)
 def parse(d):
  assert d['remaining']=='1'
  e=tuple(d['powers']);v=ctx.from_dict({tuple(k):int(c) for k,c in d['coeffs']})
  return e,v
 def den(e):return t[0]**e[0]*q[0]**e[1]*t[1]**e[2]*q[1]**e[3]*t[2]**e[4]*q[2]**e[5]
 L=[];R=[]
 for h,d in enumerate(X['slots']):
  assert h==d['slot']
  powers,numer=parse(d['content'])
  assert str(numer)in ('1','-1')
  W=[]
  for a,items in enumerate(d['primitive_coefficients']):
   assert len(items)==16
   A=[]
   for item in items:
    e,n=parse(item)
    assert e==(0,)*6
    m=[[k,int(c)]for k,c in item['coeffs']]
    assert all(not k[(a+2)%3]for k,c in m)
    pp=tuple(powers[j]if j//2==a else 0 for j in range(6))
    if a==0:
     n*=numer
     m=[[k,int(str(numer))*c]for k,c in m]
    A.append((pp,n,m))
   assert any(z[1]for z in A)
   W.append(A)
  L.append(W)
  R.append([[[list(e),m]for e,n,m in A]for A in W])
 assert len(L)==48
 E=[tuple(max(s[a][0][0][j]for s in L)for j in range(6))for a in range(3)]
 sums={i:zero for i in product(range(16),repeat=3)};ops=0
 for s in L:
  F=[[(j,p*den(tuple(E[a][i]-e[i]for i in range(6))))for j,(e,p,m) in enumerate(s[a])if p]for a in range(3)]
  for (i,p),(j,q1),(k,r) in product(*F):
   sums[i,j,k]=sums[i,j,k]+p*q1*r
   ops+=1
 J=den(tuple(sum(E[a][i]for a in range(3))for i in range(6)))
 target={(4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3)}
 assert all(z==(J if k in target else zero) for k,z in sums.items())
 O=dict(source_sha=hashlib.sha256(P.read_bytes()).hexdigest(),coefficient_ring='independent Z[t0,1/t0,1/(t0-1)] etc at the three vertices',
        format='cyclic legs a=(a,a+1 mod3); each coefficient is [exponents t0,t0-1,t1,t1-1,t2,t2-1, integer polynomial sparse monomials [triple exponent,coefficient]]',
        all_4096_coefficients_exact=True,all_48_active=True,clear_denominator_per_leg=E,products_in_coefficient_replay=ops,slot_factors=R)
 f=Path('verify-D1069-DPS48-independent-vertex-integral-laurent.json');s=json.dumps(O,separators=(',',':'))+'\n'
 f.write_text(s);print(f,hashlib.sha256(s.encode()).hexdigest(),ops,E)
if __name__=='__main__':main()
