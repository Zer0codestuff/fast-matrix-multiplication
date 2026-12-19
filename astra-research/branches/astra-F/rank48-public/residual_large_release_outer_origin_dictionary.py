#!/usr/bin/env python3
"""Exact ranks of the pure exterior tensors on saturated seven/eight-release cores."""
from pathlib import Path
import json
from residual_local_pencil_exact_slack1 import pencil,test
D=Path(__file__).resolve().parent
def main():
    out=[]
    for s in (7,8):
        for row in (D/f'residual_outer_matroid_contractions_fast_201_{s}.in').read_text().splitlines():
            tag,r,cap,*R=map(int,row.split());ds=R[:3];e=[tuple(R[j:j+3]) for j in range(3,len(R),3)]
            k=max(range(3),key=lambda j:ds[j]);a,b=(k+1)%3,(k+2)%3;d=ds[k]
            assert len(e)==s==r
            if d>=s:ans='flattening';V=None
            else:
                assert s-1 in (d,d+1)
                P,n,m=pencil(*zip(*[(q[a],q[b],q[k]) for q in e]));ans,V=test(P,n,m,s-1)
            exact=V is None
            print('size',s,'orbit',tag,ds,'lower rank S',exact,'certificate',ans,flush=True)
            out.append({'size':s,'orbit':tag,'dims':ds,'outer_rank_equals_size':exact,'certificate':ans})
    (D/'residual_large_release_outer_origin_dictionary_201.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
