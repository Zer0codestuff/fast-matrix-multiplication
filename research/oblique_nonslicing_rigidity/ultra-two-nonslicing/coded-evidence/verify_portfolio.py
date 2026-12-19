"""Independently verify every row decoder, cited compressed factor header and parent exact certificate."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import csv,gzip,hashlib,json
here=Path(__file__).parent;root=here.resolve().parents[3];assert root.name=='fmm';rows=list(csv.DictReader((here/'single_verified_leaf_portfolio.csv').open()));sourcecert={r['format']:r for r in csv.DictReader((root/'results.csv').open())};cache={};eqs=0
for z in rows:
 m,s,p=map(int,z['oriented'].split('x'));x,ss,r=map(int,z['leaf_oriented'].split('x'));assert ss==s; k,L,fee=map(int,(z['data_symbols'],z['calls'],z['leaf_price']));assert x*L==k*m and p==k*r and x<=m and fee*L==int(z['upper'])<int(z['reference']);path=root/z['leaf']
 if path not in cache:
  raw=gzip.decompress(path.read_bytes());h=raw.split(b'\n',1)[0].split();assert h[0]==b'FMMQ1';native=tuple(map(int,h[1:4]));assert sorted(native)==sorted((x,s,r)) and int(h[4])==fee;sha=hashlib.sha256(raw).hexdigest();tag='x'.join(map(str,native));
  if tag in sourcecert:
   v=sourcecert[tag];assert v['violations']=='0' and int(v['products'])==fee and v['sha256_uncompressed']==sha
  else:
   assert (native,fee)==((3,3,6),40) and sha=="dc77b47abeb2773f19c8909cea1b9e59deafbfbad8252767a8d0ed4dc25673fa";hcert=json.loads((here/"verified_smirnov.json").read_text());assert hcert["violations"]==0 and hcert["equations"]==2916
  cache[path]=sha
 # Assignment method intentionally differs for parity/every-k Vandermonde modes.
 if z['encoder']=='parity':
  assert L==k+1 and m%L==0;h=m//L;assign=[[i for i in range(L) if i!=j//h] for j in range(m)];G=[[int(i==j) if i<k else 1 for j in range(k)]for i in range(L)]
 else:
  assign=[[] for j in range(m)]
  for i in range(L):
   for j in range(i*x,(i+1)*x):assign[j%m].append(i)
  G=[[i**j for j in range(k)]for i in range(L)]
 assert all(len(js)==len(set(js))==k for js in assign) and all(sum(i in js for js in assign)==x for i in range(L))
 for js in assign:
  A=[[Q(v) for v in G[i]]+[Q(int(h==j)) for j in range(k)] for h,i in enumerate(js)];
  for j in range(k):
   n=next(n for n in range(j,k) if A[n][j]);A[n],A[j]=A[j],A[n];a=A[j][j];A[j]=[v/a for v in A[j]]
   for i in range(k):
    if i==j:continue
    a=A[i][j];A[i]=[v-a*w for v,w in zip(A[i],A[j])]
  inv=[c[k:] for c in A];assert all(sum(inv[i][j]*G[js[j]][l] for j in range(k))==int(i==l) for i,l in product(range(k),repeat=2));eqs+=k*k
print(json.dumps(dict(recipes=len(rows),actual_distinct_verified_seed_files=len(cache),decoder_scalar_equalities=eqs,violations=0,mode='composition from hash-matched exact seeds, not full expansion of each output'),indent=2))
