"""One marked ordinary vertex: experimental exact next partial cut."""
from collections import defaultdict
import json,sys
from itertools import product
from pathlib import Path
from five_cut_transport import HERE,get_seed,labels,symbolic,construct_prefix,cut_recipe
from six_cut_partial_scout import find
from replay_partial_cut import partial_cut
from partial_chain_scout import init,apply
from random import Random


def symbolic_mark(raw,d,mark):
    part,V,slot=raw
    def alias(U):
        H={}
        return tuple('X' if i==d else 'L' if i==d-1 else f'f{i}' if i<5 else 'M' if i==mark else 'v'+str(H.setdefault(i,len(H))) for i in U)
    return part,(min(alias(V[k:]+V[:k]) for k in range(3)) if part=='triangle_cube' else alias(V)),slot


def run(d,base,p):
    mark=5;w,R=init(d,base)
    if base>=0:
        q=json.load(open(HERE/f'six-cut-partial-scout-d{d}.json'))['results'][base];w,R=apply(d,w,R,q)
    L=labels(d);T=[symbolic_mark(L[i],d,mark) for i in map(int,w.ids)]
    G=defaultdict(list)
    for i,t in enumerate(T):G[t].append(i)
    out=[];dest=HERE/f'ordinary-vertex-cut-d{d}-from{base}.json'
    print('start',d,'base',base,w.shape,w.rank,flush=True)
    for a,colour in product(range(3),range(2)):
        i=colour*d+mark;c=R[a].index(i)
        for mode in ('row','col'):
            res=find(w,T,G,d,a,c,mode,R,p,mark=mark)
            if not res:continue
            role=(a+1)%3 if mode=='row' else (a-1)%3
            cols=[R[role].index(q) for q in res['fixed_col_original']];cols += [k for k,q in enumerate(R[role]) if q//d in res['ordinary_colours'] and 5<=q%d<d-1 and q%d!=mark]
            check=partial_cut(w,a,c,mode,res['pivots'],cols);assert check.rank==res['rank']
            n=defaultdict(int)
            for tag,j,cnt in res['death_seed']:n[sum(a.startswith('v') for a in tag[1])]+=cnt
            print('option',a,colour,mode,res['shape'],res['rank'],'deaths',dict(n),res['direct_deaths'],'q',res['full_pivot_count'],flush=True)
            out.append(res);dest.write_text(json.dumps(dict(d=d,base=w.rank,mark=mark,results=sorted(out,key=lambda x:x['rank'])),indent=2))

if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]))
