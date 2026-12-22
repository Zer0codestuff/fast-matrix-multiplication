#!/usr/bin/env python3
"""Matched Z catalogue closure: pads, sums, products, measured coordinate-adaptive nodes."""
from pathlib import Path
from itertools import product, permutations
from collections import defaultdict, Counter
import json,re,hashlib
import numpy as np
M=12;inf=10**9
def compos(n,d):
 if d==1:return ((n,),)
 return tuple((i,)+u for i in range(1,n-d+2)for u in compos(n-i,d-1))
def main():
 P=Path('../../../.local/ref/renew/solven.json');Data=json.loads(P.read_text())['schemes']
 D={(a,b,c):a*b*c for a in range(1,M+1)for b in range(a,M+1)for c in range(b,M+1)}
 cert={k:['classical',k]for k in D}
 opt={'720_claimed':(8,12,12),'other':(8,8,12)}
 def upd(k,n,l):
  k=tuple(sorted(k))
  if k not in D or n>=D[k]:return False
  D[k]=n;cert[k]=l;return True
 ix=Counter();ad=[]
 for r in Data:
  if 'Z'not in r.get('fields',[])or r.get('commutative') is True:continue
  if not r.get('format') or max(r['format'])>M:continue
  k=tuple(sorted(r['format']));upd(k,r['rank'],['catalogue',r['file'],r['rank']]);ix[max(k)]+=1
  if max(k)>4 or r['rank']>45 or len(r.get('multiplications',[]))!=r['rank'] or len(r.get('elements',[]))!=k[0]*k[2] and len(r.get('elements',[]))!=r['format'][0]*r['format'][2]:continue
  a,b,c=r['format'];U=[];V=[];W=[set()for _ in range(r['rank'])]
  for label,line in enumerate(r['multiplications'],1):
   q=re.fullmatch(r'm([0-9]+) = \((.*)\)\s*\*\s*\((.*)\)',line)
   if not q or int(q[1])!=label:break
   U.append(set((int(i)-1,int(j)-1)for i,j in re.findall(r'a([1-9])([1-9])',q[2])))
   V.append(set((int(i)-1,int(j)-1)for i,j in re.findall(r'b([1-9])([1-9])',q[3])))
  if len(U)!=r['rank'] or any(not x for x in U+V):continue
  for line in r['elements']:
   q=re.fullmatch(r'c([1-9])([1-9]) = (.*)',line)
   if not q:break
   for k in re.findall(r'm([0-9]+)',q[3]):W[int(k)-1].add((int(q[1])-1,int(q[2])-1))
  else:
   if not all(W):continue
   X2=[]
   for u,v,w in zip(U,V,W):
    ma=tuple((tuple(sorted(x)),tuple(sorted(y)))for x,y in (
        ({i for i,j in u},{i for i,j in w}),
        ({j for i,j in u},{i for i,j in v}),
        ({j for i,j in v},{j for i,j in w})))
    X2.append(ma)
   A=[1+max(max(max(x),max(y))for l in X2 for x,y in [l[a]])for a in range(3)]
   if sorted(A)!=sorted(r['format']):continue
   ad.append((A,X2,r['file']))
 def ordinary():
  win=0
  for a,b,c in D:
   K=(a,b,c)
   if c<M and D[K]>D[a,b,c+1]:win+=upd(K,D[a,b,c+1],['crop',(a,b,c+1),cert[a,b,c+1]])
   if b<M:
    y=tuple(sorted((a,b+1,c)));win+=upd(K,D[y],['crop',y,cert[y]])
   if a<M:
    y=tuple(sorted((a+1,b,c)));win+=upd(K,D[y],['crop',y,cert[y]])
   for i,x in enumerate(K):
    for j in range(1,x//2+1):
     v=list(K);w=list(K);v[i]=j;w[i]=x-j
     A,B=tuple(sorted(v)),tuple(sorted(w))
     win+=upd(K,D[A]+D[B],['split',i,A,B,cert[A],cert[B]])
   ds=[[d for d in range(1,v+1)if v%d==0]for v in K]
   for A0 in product(*ds):
    B0=tuple(k//d for k,d in zip(K,A0))
    if A0==(1,1,1)or B0==(1,1,1):continue
    A,B=tuple(sorted(A0)),tuple(sorted(B0))
    win+=upd(K,D[A]*D[B],['Kronecker',A0,B0,cert[A],cert[B]])
  return win
 while ordinary():pass
 first={k:(D[k],cert[k])for k in opt.values()}
 print('initial closure',len(ad),first,flush=True)
 # Adaptive evaluated on the targets with all positive coordinate widths for every integral
 # catalogue outer of max dimension <=4. A final same update can use the refreshed closure,
 # but no unlisted rational orientation or noncommutative failure can enter the price.
 rows=[]
 price=np.zeros((M+1,)*3,np.int64)
 for k in product(range(1,M+1),repeat=3):price[k]=D[tuple(sorted(k))]
 for t in (opt['720_claimed'],opt['other']):
  best=D[t];bd=None;n=0
  for dim,terms,path in ad:
   for target in sorted(set(permutations(t))):
    if any(d>x for d,x in zip(dim,target)):continue
    V=[np.array(compos(target[a],dim[a]),np.int64)for a in range(3)]
    PW=[np.stack([np.minimum(Z[:,l[a][0]].max(axis=1),Z[:,l[a][1]].max(axis=1))for l in terms],axis=1)for a,Z in enumerate(V)]
    U,VV,C=PW
    n+=len(U)*len(VV)*len(C)
    for i,x in enumerate(U):
      vals=price[x[None,None,:],VV[:,None,:],C[None,:,:]].sum(axis=2)
      u=int(vals.argmin());z=int(vals.flat[u])
      if z<best:
       j,k=divmod(u,len(C));best=z;bd=[path,target,V[0][i].tolist(),V[1][j].tolist(),V[2][k].tolist()]
  rows.append(dict(target=t,ordinary_bound=first[t][0],ordinary_provenance=first[t][1],adaptive_count=n,adaptive_bound=best,adaptive_provenance=bd))
  print(rows[-1],flush=True)
 O={'Z_seed_counts_by_max_dimensions':sorted(ix.items()),'source_sha':hashlib.sha256(P.read_bytes()).hexdigest(),
    'cap':M,'adaptive_integral_outers_max_dim':4,'adaptive_outers':len(ad),'results':rows}
 R=Path('audit-D1075-integer-prior-matched-8x12x12.json');s=json.dumps(O,indent=2)+'\n';R.write_text(s);print(hashlib.sha256(s.encode()).hexdigest())
if __name__=='__main__':main()
