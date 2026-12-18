"""Finite observation identifies which factor to prove vanishes, not a proof."""
from collections import Counter,defaultdict
import json,sys
from pathlib import Path
import numpy as np
from five_cut_transport import get_seed,construct,labels,symbolic,cut_recipe,ROOT
HERE=Path(__file__).resolve().parent

def main(d):
    S,_=get_seed();steps=cut_recipe(d,S);labs=[symbolic(q,d) for q in labels(d)]
    work=construct.square(construct.read_lita(ROOT/'.local/ref/lita.py'),2*d)
    results=[]
    for i,op in enumerate(steps):
        _,coordinate,mode=op['cut'];z=2 if mode=='row' else 0;zz=2-z
        v=work.factors[z];keep=[c for c in range(v.shape[2 if mode=='row' else 1]) if c!=coordinate]
        v=v[:,:,keep] if mode=='row' else v[:,keep,:];direct=np.any(v,axis=(1,2));del v
        oldid=list(map(int,work.ids));work,_=work.cut(*op['cut'],op['pivots']);remaining=set(map(int,work.ids));sig=defaultdict(Counter)
        for j,h in enumerate(oldid):sig[labs[h]][-1 if h in remaining else zz if direct[j] else z]+=1
        for tag,Q in sig.items():assert len(Q)==1,(tag,Q)
        dead=[(k,next(iter(v)),sum(v.values())) for k,v in sorted(sig.items()) if -1 not in v]
        b=Counter((k[0],z,sum(q[:1]=='v' for q in k[1])) for k,z,_ in dead)
        print(i+1,work.rank,len(dead),sum(n for _,_,n in dead),b,flush=True)
        results.append(dead)
    (HERE/'five-cut-death-seed.json').write_text(json.dumps(dict(d=d,stages=results),indent=2))

if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 13)
