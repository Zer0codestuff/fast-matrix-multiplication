#!/usr/bin/env python3
"""Independent finite check of the signed paired-space claims used for the last 6-cross profile."""
from pathlib import Path
from itertools import product,combinations
import json
from fmm_a2203_kernel_dissection_no_double_replay import f

def rank(X):
 B={}
 for v in X:
  while v:
   p=v&-v
   if p not in B:B[p]=v;break
   v^=B[p]
 return len(B)

def span(X):
 D={0}
 for x in X:D|={v^x for v in D}
 return frozenset(D)

def combos(B):
 B=list(B);Z=[]
 for V in product(range(2),repeat=len(B)):
    Z.append(tuple(sum(x_i*v for x_i,v in zip(vals,V))%2 for vals in zip(*B)))
 return Z

def main():
 J=next(x for x in json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'))if x['k']==17)
 A=[tuple(tuple(map(int,v))for v in t)for t in J['terms']]
 # A-slices of R in the B_R by Cproj space, via direct coefficient extraction.
 R=f([(u,b,tuple(c[j]for j in (0,1,2,3,11)))for u,b,c in A]);iB=(0,1,2,3,8,9)
 Z=combos([tuple(R.get((u,b,k),0)for k in range(5)for b in iB)for u in (0,1,2,10)])
 M=[tuple(sum(v[i*6+j]<<j for j in range(6))for i in range(5))for v in Z]
 assert len(set(M))==16
 X={span(r)for r in M if rank(r)==2}
 assert len(X)==6
 all_planes={span(P)for P in combinations(range(1,64),2)};assert len(all_planes)==651
 for P0 in all_planes:
    K=[tuple(min(v^x for x in P0)for v in t)for t in M]
    if len(set(K))==16:continue
    V=[sum(v<<(6*i)for i,v in enumerate(t))for t in K if rank(t)==1]
    assert rank(V)<(len(set(K))-1).bit_length()
 # C-slices of L in projected U by B_L; reconstruct all matrices independently.
 L=f([((u[4],u[6]-u[7],u[8],u[11]),b,c)for u,b,c in A]);iB2=(3,4,5,6)
 Z2=combos([tuple(L.get((u,b,k),0)for u in range(4)for b in iB2)for k in (5,7,9)])
 M2=[tuple(sum(v[i*4+j]<<j for j in range(4))for i in range(4))for v in Z2]
 assert len(set(M2))==8
 R2=[(i,tuple(sorted(span(z))))for i,z in enumerate(M2)if rank(z)==2 and 1 in span(z)]
 assert R2==[(2,(0,1,4,5))]
 for P0 in {span(P)for P in combinations(range(1,16),2)}:
    K={tuple(min(v^x for x in P0)for v in t)for t in M2}
    assert len(K)>=4
 out=dict(right_planes_total=len(all_planes),right_rank2_planes=[sorted(v)for v in sorted(X,key=lambda t:sorted(t))],
          left_rank2_planes_containing_e3=R2,left_all_2planes_image_dimension_at_least_two=True)
 Path('FMM-A2209-six-crossed-paired-pencils-audit.json').write_text(json.dumps(out,indent=2)+'\n')
 print(out,flush=True)
if __name__=='__main__':main()
