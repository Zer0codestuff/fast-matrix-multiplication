"""Classes of ordinary stock tags gained/lost in the multi-star chart."""
from replay_E35_Cstar_opposite_half_zero_core_physical import raw
from replay_E35_Cstar_opposite_multistar_trade import raw_star
from collections import Counter
import json,time
from pathlib import Path
from itertools import permutations

def run():
    t0=time.monotonic();R=[]
    for d,m,o in ((6,3,1),(8,5,1),(9,4,2),(11,6,2)):
        S,V,M,U,I,Y=raw(d,m,o);base=set(I)
        for b in sorted({1,2,m}):
            S,V,M,U,I,Y,x=raw_star(d,m,o,b);G=set(I);Z=sorted(base-G);J=sorted(G-base)
            row=dict(d=d,m=m,offset=o,b=b,increment_removed=len(Z),revived=len(J),removed_tags=Z,revived_tags=J,removed_classes={f'{a}:{r}':n for (a,r),n in sorted(Counter((a,c)for a,v,c in Z).items())},revived_classes={f'{a}:{r}':n for (a,r),n in sorted(Counter((a,c)for a,v,c in J).items())},B_live=len(G),B_mask=len(M[1]),seconds=time.monotonic()-t0)
            print({k:v for k,v in row.items()if k not in ('removed_tags','revived_tags')},flush=True);R.append(row)
    Path('B-E35-OPPOSITE-MULTISTAR-TAGS.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':run()
