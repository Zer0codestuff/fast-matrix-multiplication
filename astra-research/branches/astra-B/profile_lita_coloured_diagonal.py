"""Find exact rank-one deaths after paired-diagonal restriction of square LITA."""
from pathlib import Path
from itertools import product
from collections import Counter
import json,sys,gc
from lita_square_circuit import build
from e12_circuit import tags,canonical
from specialize_fmm_crop import projection,sparse_zeros

def run(d):
    n,T,O,W,M,R=build(d);raw=list(tags(d));assert len(raw)==len(W)
    out={}
    for lay in ('colour-outer','colour-inner-native','colour-inner-mixed'):
        f=(lambda i:i) if lay=='colour-outer' else (lambda i:i%d) if lay=='colour-inner-native' else (lambda i:i//2)
        mask=[f(i)!=f(j) for i,j in product(range(n),repeat=2)]
        death=[]
        for t,o in zip(T,O):
            a,x,h=projection(t,o,mask);Z,num=sparse_zeros(a,x)
            death.append({i for i,v in enumerate(x) if not v or abs(v) in Z})
        K=[sum(1<<p for p,L in enumerate(death) if i in L) for i in range(len(W))]
        data=[dict(tag=t,canonical=canonical(t,d),mask=K[i]) for i,t in enumerate(raw) if K[i]]
        out[lay]=dict(masks=dict(Counter(K)),death_counts=list(map(len,death)),data=data)
        print(d,lay,out[lay]['masks'],out[lay]['death_counts'],flush=True);gc.collect()
    Path(f'LITA-COLOURED-DIAGONAL-EXACT-d{d}.json').write_text(json.dumps(dict(d=d,rank=len(W),layouts=out),indent=2)+'\n')

if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 24)
