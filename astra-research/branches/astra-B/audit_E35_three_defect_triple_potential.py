"""All exact triple residuals of the reciprocal colour potentials."""
from pathlib import Path
from itertools import product
from collections import Counter,defaultdict
from math import lcm
import json,sys,time
from E35_logical_potential_exact import directions
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,raw_module,trace
from complete_fmm_crop import rows

def run(d):
 t0=time.monotonic();n=2*d+1;m=2*d;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,1,2));ks=[S[k]*S[(k+1)%3]for k in range(3)];D=[];g=directions(d)
 for k in range(3):
    E,R=build_map(n,k,S,Fill,P,Q,True,True,set(),tuned=True,free_gamma=True,ghost=(m,g,'coherent'));X=rows(E);A=[]
    for i in R:A.append(tuple((u-ks[k],v)for u,v in X(i).items()if ks[k]<=u<ks[k]+m))
    t=lcm(*(c.denominator for Y in A for i,c in Y));D.append([tuple((i,int(c*t))for i,c in Y)for Y in A]);print('expanded',d,k,'denominator',t,flush=True)
 res=defaultdict(int);count=0
 for A,B,C in zip(*D,strict=True):
    count+=len(A)*len(B)*len(C)
    for (i,u),(j,v),(k,w)in product(A,B,C):res[i,j,k]+=u*v*w
 bad=[(k,v)for k,v in res.items()if v];H=Counter(tuple(int(q>=d)for q in k)for k,v in bad)
 out=dict(d=d,shape=S,potential_triples=m**3,contributions=count,bad=len(bad),types=list(H.items()),first=bad[:12],seconds=time.monotonic()-t0,
    scope='all exact third ghost derivatives; pairwise and single compatibility are separate')
 Path(f'B-E35-THREE-DEFECT-TRIPLE-POTENTIAL-d{d}.json').write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
