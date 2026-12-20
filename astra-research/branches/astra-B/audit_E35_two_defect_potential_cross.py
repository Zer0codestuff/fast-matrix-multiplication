"""Exact compatibility of the logical potential subspaces after two E35 defects."""
from pathlib import Path
from itertools import product
from collections import defaultdict,Counter
from fractions import Fraction as F
from math import lcm
import json,sys,time
from E35_logical_potential_exact import directions
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,raw_module,trace
from complete_fmm_crop import rows

def run(d):
 t0=time.monotonic();n=2*d+1;m=2*d;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,1));ks=[S[k]*S[(k+1)%3]for k in range(3)];D=[];g=directions(d)
 for k in range(3):
    E,R=build_map(n,k,S,Fill,P,Q,True,True,set(),tuned=True,free_gamma=True,ghost=(m,g,'coherent')if k!=1 else None);X=rows(E);A=[]
    for i in R:
        Y=tuple((u if k==1 else u-ks[k],v)for u,v in X(i).items()if k==1 or ks[k]<=u<ks[k]+m);A.append(Y)
    t=lcm(*(c.denominator for Y in A for i,c in Y));D.append([tuple((i,int(c*t))for i,c in Y)for Y in A]);print('expanded',d,k,'denominator',t,flush=True)
 res=[{}for _ in range(m*m)];count=0
 for A,B,C in zip(*D,strict=True):
    if not (A and B and C):continue
    count+=len(A)*len(B)*len(C)
    for i,u in A:
        for j,v in C:
            h=res[i*m+j];z=u*v
            for k,w in B:
                x=h.get(k,0)+w*z
                if x:h[k]=x
                else:h.pop(k,None)
 types=Counter();bad=[]
 for i in range(m):
    for j in range(m):
        H=res[i*m+j]
        if H:bad.append((i,j,len(H),list(H.items())[:4]));types[int(i>=d),int(j>=d)]+=1
 out=dict(d=d,shape=S,phase_pair=[0,2],types=[(k,v)for k,v in sorted(types.items())],bad=bad,potential_pairs=m*m,contributions=count,seconds=time.monotonic()-t0,
    scope='individual two-defect directions checked separately. Mixed derivative checked over exact rationals with B gamma independent; full linear potential space compatibility only when all mixed coefficients vanish')
 Path(f'B-E35-TWO-DEFECT-POTENTIAL-CROSS-d{d}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v if k!='bad'else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
