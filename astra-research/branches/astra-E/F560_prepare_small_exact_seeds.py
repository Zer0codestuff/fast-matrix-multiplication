from pathlib import Path
from fractions import Fraction
from math import gcd,lcm
import json, hashlib
from F135_materialize_r45_fixture_leaves import db,stockflat
from F258_stock_arithmetic_exact_beam import get

P=Path('../../../.local/ref/FastMatrixMultiplication/schemes/known/avivorly/2x6x7_m65_Z.json')
def tensor_ok(T,m):
 C=[0]*(12*6*m*2*m)
 for A,B,W in T:
  for i,a in enumerate(A):
   if a:
    for j,b in enumerate(B):
     if b:
      for k,w in enumerate(W):
       if w:C[(i*6*m+j)*2*m+k]+=a*b*w
 return all(C[(i*6*m+j)*2*m+k]==int(i%6==j//m and j%m==k//2 and k%2==i//6) for i in range(12) for j in range(6*m) for k in range(2*m))

for m,r in [(6,56),(7,65)]:
 packs=[]; meta=[]
 for j in db.values():
  if sorted(j["format"])!=[2,6,m] or j["rank"]!=r or "mod2" in j["file"]:continue
  q=stockflat(j['file'],f'F560-m{m}-{len(packs)}',(2,6,m));shape,T=get(q['leaf']);assert shape==(2,6,m)
  Z=[]
  for R in T:
   w=Fraction(1);J=[]
   for A in R:
    A=list(map(lambda x:Fraction(str(x)),A));s=lcm(*(x.denominator for x in A));C=[int(x*s) for x in A];g=gcd(*C);w*=Fraction(g,s);J.append([x//g for x in C])
   if w.denominator!=1:break
   J[2]=[x*w.numerator for x in J[2]];Z.append(J)
  if len(Z)!=r or not tensor_ok(Z,m):continue
  packs.append(Z);meta.append(q)
 if m==7:
  Q=json.loads(P.read_text());T=[]
  for a,b,w in zip(*(Q[k]for k in 'uvw')):T.append((a,b,w))
  assert tensor_ok(T,m);packs.append(T);meta.append(dict(source=str(P),sha256=hashlib.sha256(P.read_bytes()).hexdigest(),rank=r,shape=[2,6,m]))
 with open(f'F560-m{m}-integer-seeds.txt','w') as f:
  print(len(packs),file=f)
  for T in packs:
   print(len(T),file=f)
   for R in T:print(*[u for f0 in R for u in f0],file=f)
 Path(f'F560-m{m}-seed-provenance.json').write_text(json.dumps(meta,indent=2)+'\n')
 print(m,meta,flush=True)
