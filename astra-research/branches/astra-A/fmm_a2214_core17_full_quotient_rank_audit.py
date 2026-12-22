#!/usr/bin/env python3
"""Independent all-binary-middle-subspace audit of the characteristic-free quotient lemmas."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
from fmm_a2203_kernel_dissection_no_double_replay import f
from fmm_a2209_six_crossed_paired_pencil_replay import rank,span,combos

def spaces(n):
 D={frozenset({0})}
 while True:
    Z={U|frozenset(v^x for x in U)for U in D for v in range(1,1<<n)if v not in U}
    if Z.issubset(D):return D
    D|=Z

def rowspace(W,rows,cols,b):
 return combos([tuple(W.get((i,j,k),0)for k in cols for j in b)for i in rows])
def audit(M,n,qual):
 V=spaces(n); C=Counter();H={}
 for U in V:
    v=len(U).bit_length()-1
    Q={tuple(min(x^q for q in U)for x in r)for r in M}
    rr=(len(Q)-1).bit_length()
    if not qual(v,rr,None):
       p=rank(sum(x<<(n*i)for i,x in enumerate(r))for r in Q if rank(r)==1)
       assert qual(v,rr,p),(v,rr,p,U)
       C[v,rr,p]+=1
    H[v]=H.get(v,0)+1
 return dict(counts=H,replayed_rank_one_span=[(k,v)for k,v in sorted(C.items())])

def main():
 J=next(x for x in json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'))if x['k']==17)
 A=[tuple(tuple(map(int,v))for v in t)for t in J['terms']]
 R=f([(u,b,tuple(c[j]for j in (0,1,2,3,11)))for u,b,c in A])
 L=f([((u[4],u[6]-u[7],u[8],u[11]),b,c)for u,b,c in A])
 ZR=rowspace(R,(0,1,2,10),range(5),(0,1,2,3,8,9))
 MR=[tuple(sum(v[i*6+j]<<j for j in range(6))for i in range(5))for v in ZR]
 ZL=combos([tuple(L.get((u,b,k),0)for u in range(4)for b in (3,4,5,6))for k in (5,7,9)])
 ML=[tuple(sum(v[i*4+j]<<j for j in range(4))for i in range(4))for v in ZL]
 def right(v,r,o):
    if v==0:return r==4 # stronger rank-7 proof given by rank-one locus of B-held space, not this flattening
    if r>=6-v:return True
    if o is None:return False
    return r+1>=6-v and o<r
 def left(v,r,o):return r>=4-v if v else r==3
 DVR=audit(MR,6,right);DVL=audit(ML,4,left)
 assert sum(DVR['counts'].values())==2825
 assert sum(DVL['counts'].values())==67
 out=dict(right=DVR,left=DVL)
 Path('FMM-A2214-all-middle-subspaces-audit.json').write_text(json.dumps(out,indent=2)+'\n')
 print(out,flush=True)
if __name__=='__main__':main()
