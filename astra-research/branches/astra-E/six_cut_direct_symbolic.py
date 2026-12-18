"""Certify direct pruning at sixth coordinate choices, for a real baseline."""
from collections import Counter
from math import prod
import json
from five_cut_symbolic import K,co,init,decode,vs
from six_cut_symbolic import as_tuple,terminal_coords,HERE


def run():
    z=json.load(open(HERE/'direction-scout-d9.json'));m0=z['d']-6
    init(5);out=[]
    for r in z['results']:
        if r['count']<23 or len(r['coord_support'])!=1:continue
        x=r['axis'];j=(x-1)%3 if r['mode']=='row' else x
        a,b=divmod(r['coord_support'][0][0],z['d']);b=5 if b==z['d']-1 else b;c=(a,b)
        H=Counter();N=0
        for tag,k in r['tags']:
            t=decode(as_tuple(tag));q=len(vs(*t[1]));h=3 if q==3 and t[0]=='triangle_cube' else 1
            assert k*h==prod(m0-i for i in range(q))
            for u,v in terminal_coords(t,j,x,c):assert not co(5,j,t,u,v),(x,j,tag,u,v);N+=1
            H[q]+=K(1)/h
        y=dict(axis=x,coordinate=c,mode=r['mode'],removed={k:str(v) for k,v in sorted(H.items())},coefficients=N)
        out.append(y);print(json.dumps(y),flush=True)
    (HERE/'six-cut-direct-symbolic.json').write_text(json.dumps(out,indent=2))

if __name__=='__main__':run()
