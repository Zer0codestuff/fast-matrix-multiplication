from pathlib import Path
from random import Random
from fractions import Fraction as F
from time import perf_counter
import json,sys
from E36_odd_edge_defect_abstract import abstract
from edge_pair_collision_beam_open import canonical,delta,merge,exchanges,score
p=Path(__file__).resolve().parent
rng=Random(139871);T=canonical(abstract());B=[canonical(abstract(a)) for a in map(F,(0,1,-1,2,-2,F(1,2),F(-1,2)))];seen=set(B);stamp=perf_counter();D0=[]
W,depth=map(int,sys.argv[1:]);M=None
for h in range(depth):
    D=[];m=0
    for S in B:
        for U in exchanges(S,True):
            if U in seen:continue
            seen.add(U);m+=1;V=merge(U)
            if V is not None:
                assert not delta(T,V);M=dict(after=len(V),terms=[[str(w),*X] for w,*X in V],depth=h+1);break
            D.append((score(U),rng.random(),U))
        if M:break
    if M:break
    D.sort(reverse=True);B=[T for _,_,T in D[:W]];D0.append(dict(depth=h+1,proposals=m,kept=len(B),strongest_score=D[0][0] if D else None));print(D0[-1],len(seen),'sec',round(perf_counter()-stamp,1),flush=True)
    if not B:break
(p/'E36-odd-universal-edge-defect-open-beam.json').write_text(json.dumps(dict(found=M,visited=len(seen),runs=D0),indent=2)+'\n')
