#!/usr/bin/env python3
"""Independent A2203 coefficient and all F2 saturated-mask obstruction replay."""
from itertools import product
from pathlib import Path
from collections import defaultdict
import json

def add(D,x,y):
    D[x]+=y
    D.setdefault(x,0)

def f(T):
 A=defaultdict(int)
 for v,w,z in T:
    for (i,u),(j,x),(k,y) in product(*[[(i,v)for i,v in enumerate(W)if v]for W in (v,w,z)]):
      A[i,j,k]+=u*x*y
 return {k:x for k,x in A.items()if x}

def main():
 J=next(x for x in json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'))if x['k']==17)
 A=[tuple(tuple(map(int,v))for v in t)for t in J['terms']]
 allT=f(A)
 BL={3,4,5,6};BR={0,1,2,3,8,9}
 def proR(v):return tuple(v[i]for i in [0,1,2,3,11])
 def proL(v):return v[4],v[6]-v[7],v[8],v[11]
 T1=f([(u,b,proR(c))for u,b,c in A]);T2=f([(proL(u),b,c)for u,b,c in A])
 assert set(x[1]for x in T1)==BR and set(x[1]for x in T2)==BL
 assert not f([(proL(u),b,proR(c))for u,b,c in A])
 assert {(i,k):x for (i,j,k),x in allT.items()if j==7}=={(9,10):1}
 assert {(i,k):x for (i,j,k),x in allT.items()if j==4}=={(4,5):1,(5,6):1}
 ux=[0,1,2,10];v0=[i for i in range(12)if i not in ux];w0=[0,1,2,3,4,6,7,10,11]
 uu=lambda u:tuple(u[i]for i in v0)
 ww=lambda w:tuple(w[i] if i!=7 else w[7]+w[8] for i in w0)
 Q=f([(uu(u),b,ww(c))for u,b,c in A])
 A0=[{0:1},{2:1},{3:1,4:1},{6:1}];C0=[4,5,6,7];B0=[{3:1},{4:1},{5:1},{7:1,8:-1}]
 Q2={}
 for v,b,k in zip(A0,B0,C0):
    for (i,x),(j,y)in product(v.items(),b.items()):Q2[i,j,k]=x*y
 Q2[2,8,7]=1
 assert Q==Q2
 masks=[(tuple(i for i,v in enumerate(w)if v==1),tuple(i for i,v in enumerate(w)if v==2))
        for w in product(range(3),repeat=4)if w[1]==1 or w[3]==2]
 left=0;right=0
 for E,F in masks:
    if 3 in E or 3 in F:left+=1;continue
    assert 1 in E and 1 not in F
    T={i for i in (0,1,2,3)if i not in E and i not in F}
    assert not any(B0[i].get(4,0)for i in T)
    # e6 is outside Y+span(chosen c_i), by its own coordinate.
    assert 1 not in F;assert all(i in (0,2)for i in F)
    right+=1
 R=dict(source='A2150 actual integer core17',rank_projected_middle_dimensions=[6,4,5],right_B=sorted(BR),left_B=sorted(BL),axis_masks=len(masks),excluded_by_e7=left,excluded_by_e4=right)
 print(R,flush=True)
 Path('FMM-A2203-core17-no-double-independent-coefficients.json').write_text(json.dumps(R,indent=2)+'\n')

if __name__=='__main__':main()
