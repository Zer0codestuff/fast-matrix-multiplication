"""Exact tags lost to the narrow/full physical B band in the opposite-half chart."""
from replay_E35_Cstar_opposite_half_zero_core_physical import raw
from collections import Counter
import json,time
from pathlib import Path
from itertools import permutations

def run():
    t0=time.monotonic();R=[]
    for d,m,o in ((6,3,1),(8,5,1),(9,4,2),(11,6,2)):
        S,V,M,U,I,Y=raw(d,m,o);base=set(I);old=base
        for b in (1,2):
            S,V,M,U,I,Y=raw(d,m,o,bmode=b);G=set(I);Z=sorted(old-G);J=sorted(G-old)
            row=dict(d=d,m=m,offset=o,b=b,increment_removed=len(Z),revived=len(J),removed_tags=Z,revived_tags=J,counts={f'{a}:{r}':n for (a,r),n in sorted(Counter((a,c)for a,v,c in Z).items())},B_live=len(G),B_mask=len(M[1]),seconds=time.monotonic()-t0)
            print({k:v for k,v in row.items()if k not in ('removed_tags','revived_tags')},flush=True);R.append(row);old=G
    Path('B-E35-OPPOSITE-EXTRA-B-TAGS.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':run()
