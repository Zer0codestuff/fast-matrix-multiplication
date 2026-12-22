#!/usr/bin/env python3
"""Modular certificates for splitting every at-most-five-leaf 336 query."""
import hashlib,json
from pathlib import Path
from collections import defaultdict, Counter
from itertools import combinations,product
import numpy as np
from verify_D873_DPS48_full_tangent import mod
P=251
def modnp(A):return mod(A%P,P)
def main():
 IX=Path('D1059-macro5.out');D=Path('verify-D1046-DPS48-all-ring-336-Eisenstein.json')
 E=Path('verify-D1046-DPS48-all-ring-336-Eisenstein-block-tape.json')
 X=np.array([A['integer_primitive_outer_maps']for A in json.loads(E.read_text())['all_primitive_outer_map_contents']],np.int64)
 Z=[X[:,a].transpose(0,2,1,3).reshape(48,4,64)if a<2 else X[:,a].transpose(0,3,1,2).reshape(48,4,64)for a in range(3)]
 assert np.array_equal(np.loadtxt('D1048-planes.in',dtype=np.int64).ravel(),np.array(Z).ravel())
 F=np.array(json.loads(D.read_text())['term_factors'],np.int64).reshape(48,7,3,64)
 order=np.array([8*(2*i+r)+2*j+s for i,j,r,s in product(range(4),range(4),range(2),range(2))])
 F=F[:,:,:,order]
 mp=defaultdict(set)
 for line in IX.open():
  ax,k,mask=map(int,line.split());assert mask.bit_count()==k
  mp[tuple(i for i in range(48)if mask>>i&1)].add(ax)
 for a in range(3):
  for i,j in combinations(range(48),2):assert modnp(Z[a][[i,j]].reshape(8,64)).rank()==8
  for i in range(48):assert modnp(np.r_[Z[a][i],F[i,:,a]]).rank()==4
 for i in range(48):
  for a,b in combinations(range(3),2):
   assert modnp((F[i,:,a,:,None]*F[i,:,b,None,:]).reshape(7,4096)).rank()==7
 X={};cert=[];fail=[]
 for K,S in sorted(mp.items()):
  if len(S)<2:continue
  assert len(K)==5 and len(S)==2
  a=next(j for j in range(3)if j not in S)
  b,c=sorted(S)
  for i in K:
   XY=[]
   for j in (b,c):
    if (i,j)not in X:
     H,r=modnp(Z[j][i]).rref();assert r==4
     H=np.array(H.entries(),np.int64).reshape(4,64)
     piv=[np.flatnonzero(h)[0]for h in H];rest=[k for k in range(64)if k not in piv]
     W=F[:,:,j]
     X[i,j]=(W[:,:,rest]-W[:,:,piv]@H[:,rest])%P
    XY.append(X[i,j][[k for k in K if k!=i]].reshape(28,60))
   L=(XY[0][:,:,None]*XY[1][:,None,:]).reshape(28,3600)
   H,r=modnp(L).rref()
   if r!=28:fail.append((K,a,i,r));continue
   piv=[next(k for k in range(3600)if H[h,k])for h in range(28)]
   d=int(modnp(L[:,piv]).det());assert d
   cert.append(dict(K=K,direct_axis=a,home=i,quotient_pivots=piv,det=d))
 print('cohorts',Counter((len(k),len(v))for k,v in mp.items()),'pass',len(cert),'fail',len(fail),Counter(x[-1]for x in fail))
 print(fail[:5],flush=True)
 O={'prime':P,'flat_source_sha256':hashlib.sha256(D.read_bytes()).hexdigest(),
    'block_source_sha256':hashlib.sha256(E.read_bytes()).hexdigest(),'input_sha256':hashlib.sha256(IX.read_bytes()).hexdigest(),
    'deficient_cohort_histogram':[(k,n,v)for (k,n),v in sorted(Counter((len(k),len(v))for k,v in mp.items()).items())],
    'pair_planes_checked':3*48*47//2,'single_leaf_pairs_checked':48*3,'cert_count':len(cert),'certs':cert,'fails':fail}
 f=Path('verify-D1060-DPS48-five-leaf-offdiagonal.json');s=json.dumps(O,separators=(',',':'))+'\n';f.write_text(s);print(hashlib.sha256(s.encode()).hexdigest())
if __name__=='__main__':main()
