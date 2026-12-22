"""Exact physical audit and invariants of the second KW projected strict153."""
from pathlib import Path
from itertools import product,permutations
from collections import Counter
import json,hashlib
from flint import fmpz_mat as M

def verify(P):
 T=json.loads(P.read_text())
 R=[ [ [0]*36 for _ in range(36)]for _ in range(36)]
 L=[]
 for U,V,W in zip(*(T[k]for k in 'uvw')):
  assert all(len(v)==36 and {0,1,-1}.issuperset(v)for v in (U,V,W))
  L.append(tuple(M(6,6,v).rank()for v in (U,V,W)))
  for i in range(36):
   if not U[i]:continue
   for j in range(36):
    c=U[i]*V[j]
    if not c:continue
    for k in range(36):R[i][j][k]+=c*W[k]
 q=sum(R[a][b][c]!=int(a%6==b//6 and b%6==c//6 and c%6==a//6)for a,b,c in product(range(36),repeat=3))
 assert q==0
 return T,L

def main():
 P=Path('FMM-A2031-KW-153-new-ternary-lift-result-TERNARY-EXACT-0.json')
 T,L=verify(P);D=Counter(L)
 assert len(L)==153
 C={}
 for s in ('FMM-A1993-KW-153-fixed-support-lift-result-TERNARY-EXACT-0.json','FMM-A1538-inner-sequential-v2-2-r153.json','FMM-A1538-inner-sequential-v2-3-r153.json'):
  r=Path(s);Y=json.loads(r.read_text())
  M0=[tuple(M(6,6,v).rank()for v in t)for t in zip(*(Y[k]for k in 'uvw'))] if all(k in Y for k in 'uvw') else None
  if M0 is None:continue
  C[s]={'pattern_matches_under_axis_permutation':[p for p in permutations(range(3))if Counter(tuple(z[q]for q in p)for z in M0)==D],
       'rank_pattern':sorted(Counter(M0).items())}
 def nums(p0):
  a=list(map(int,Path(p0).read_text().split()));return {tuple(a[i:i+3])for i in range(4,len(a),3)}
 P0=nums('FMM-A2029-KW-free-bank-binary-walk')
 Q0=nums('FMM-A1989-KW-F2-improved-1.txt')
 A0={tuple(a)for a in ([sum((int(z)%2)<<j for j,z in enumerate(v))for v in n]for n in zip(*(T[k]for k in 'uvw')))}
 assert P0==A0
 R=dict(source=P.name,sha=hashlib.sha256(P.read_bytes()).hexdigest(),verifier='dense independent ordered integer loops',products=153,checked=46656,errors=0,
        shared_binary_products_prior_KW=len(P0&Q0),rank_pattern=sorted(D.items()),comparators=C)
 print('exact',R,flush=True)
 with Path('FMM-A2033-KW-nonuniform-153-independent-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
