"""Small exact flip search on even-square boundary/center and two-boundary clusters."""
from pathlib import Path
from itertools import product
from random import Random
from fractions import Fraction as F
import json,sys,time
from edge_pair_collision_beam_open import canonical,delta,merge,exchanges,score
from E68_even_full_boundary_packets import read,reduce
p=Path(__file__).resolve().parent
def run(n,kind,w,d):
 T0=read(n)
 if kind=='boundary':raw=T0[kind,2]
 elif kind=='center':raw=T0[kind,n//2]
 elif kind=='boundarycenter':raw=T0['boundary',2]+T0['center',n//2]
 elif kind=='twoboundary':raw=T0['boundary',2]+T0['boundary',3]
 else:raise ValueError(kind)
 T0,span,V=reduce(raw);T=canonical((F(1),*A)for A in T0);B=[T];seen=set(B);stamp=time.perf_counter();rg=Random(139871)
 J=[]
 for u in range(d):
    D0=[];attempts=0
    for A in B:
        for A1 in exchanges(A,True):
           if A1 in seen:continue
           attempts+=1;seen.add(A1);Q=merge(A1)
           if Q is not None:
              assert not delta(T,Q)
              out=dict(rank=len(Q),start=len(T),depth=u+1,coords=V,terms=[[str(t),*[list(A)for A in R]]for t,*R in Q])
              (p/f'E72-even-n{n}-{kind}-flip-result.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items()if k!='terms'},flush=True);return
           D0.append((score(A1),rg.random(),A1))
    D0.sort(reverse=True);B=[v for _,_,v in D0[:w]]
    A=dict(depth=u+1,attempts=attempts,seen=len(seen),beam=len(B),strongest=D0[0][0]if B else None,sec=time.perf_counter()-stamp);J.append(A);print(A,flush=True)
    if not B:break
 (p/f'E72-even-n{n}-{kind}-flip-result.json').write_text(json.dumps(dict(rank=None,start=len(T),span=span,visited=len(seen),records=J),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]),int(sys.argv[4]))
