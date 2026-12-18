"""Finite exact check of the mixed-orientation aggregate slice witness."""
from collections import defaultdict
from itertools import product
import json,sys
from pathlib import Path

def rank(rows):
    p=1000000007;e={}
    for r in rows.values():
        x={k:a%p for k,a in r.items() if a%p}
        while x:
            h=min(x);v=x[h]
            if h not in e:e[h]={k:c*pow(v,-1,p)%p for k,c in x.items()};break
            for k,c in e[h].items():
                b=(x.get(k,0)-v*c)%p
                if b:x[k]=b
                else:x.pop(k,None)
    return len(e)

def run(q,s0,s1):
    bits=[0]*s0+[1]*s1;m=len(bits);rows=defaultdict(dict);left={} 
    # X of copies 1,2,3 goes to modes A,B,C. The smaller terms are Y_i, Z_j
    # for orientation 0, and Y_j, Z_i for orientation 1.
    a0=0;a1=s0;h3=0
    for e1,e2,e3 in product(range(m),repeat=3):
        if e2 not in (a0,a1) or e3!=h3:continue
        for i1,j1,i2,j2,i3,j3 in product(range(q),repeat=6):
            v1,w1=(i1,j1) if bits[e1]==0 else (j1,i1)
            v2,w2=(i2,j2) if bits[e2]==0 else (j2,i2)
            v3,w3=(i3,j3) if bits[e3]==0 else (j3,i3)
            # In copy 2 the shared mode X has swapped with Y; in copy 3
            # it has swapped with Z. Require the remaining A slots fixed.
            if v2 or w3 or i1 or j1!=int(e2==a1):continue
            B=(e1,v1,i2,j2,e3,v3);C=(e1,w1,e2,w2,i3,j3)
            rows[B][C]=rows[B].get(C,0)+1
    r=rank(rows);est=2*m*q*q-s0*q;assert r==est,(q,s0,s1,r,est)
    assert r%(m*q*q)!=0;return dict(q=q,s0=s0,s1=s1,rank=r,formula=est,MM_side=m*q*q)

if __name__=='__main__':
    out=[run(q,a,b) for q,a,b in [(2,1,1),(3,1,1),(2,2,1),(3,1,2),(4,2,3)]];
    p=Path(__file__).resolve().parent/'C-FMM-31-complement-aggregate-audit.json';p.write_text(json.dumps(out,indent=2)+'\n');print(out)
