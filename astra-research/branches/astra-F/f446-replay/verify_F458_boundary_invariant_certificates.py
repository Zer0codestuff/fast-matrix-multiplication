"""Verify stored residue unit contractions; independent of the C++ orbit scout."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
p=Path(__file__).parent
D=json.loads((p/'scout_F458_D1069_all_residue_boundary_invariants.json').read_text())
K={''.join(map(str,z['state'])):z['terms']for z in D}
F=(p/'F458_boundary_search.log').read_text().splitlines()
def mat(A,B):return [sum(A[4*i+k]*B[4*k+j]for k in range(4))%2 for i,j in product(range(4),repeat=2)]
def tr(A):return sum(A[i]for i in range(0,16,5))%2
I=[int(i%5==0)for i in range(16)]
Y={};i=0
while i<len(F):
 if F[i].startswith('state '):
  state=F[i].split()[1];i+=1;continue
 if F[i].startswith('end '):i+=1;continue
 h=F[i].split();assert h[0]=='witness'
 n=int(h[1]);e=tuple(map(int,h[3:]))
 A,B,C,S=[list(map(int,F[i+j].split()))for j in range(1,5)]
 assert len(A)==len(B)==len(C)==len(S)==n and Counter(A)==Counter(B)==Counter(C)and sorted(S)==list(range(n))
 M=K[state]
 assert e==tuple(sum(M[j]['E'][i]for j in A)for i in range(3))
 H=[mat(mat(M[a]['N'][0],M[b]['N'][1]),M[c]['N'][2])for a,b,c in zip(A,B,C)]
 seen=set()
 for j in range(n):
  if j in seen:continue
  q=j;V=I
  while q not in seen:
   seen.add(q);V=mat(V,H[q]);q=S[q]
  assert q==j and tr(V)==1
 if min(e)>=0<max(e):
  assert state not in Y
  Y[state]=dict(state=state,valuation_exponents=e,A=A,B=B,C=C,cyclic_successor=S,leading_numerator_mod2=1)
 i+=5
assert len(Y)==21 and all(''.join(x)in Y for x in product('01',repeat=3))
Z={'covered':list(sorted(Y)),'unresolved':sorted(set(K)-set(Y)),'witnesses':list(Y.values())}
(p/'verify_F458_boundary_invariant_certificates.json').write_text(json.dumps(Z,indent=2)+'\n')
print('verified 21 classes; no exclusions claimed for',Z['unresolved'])
