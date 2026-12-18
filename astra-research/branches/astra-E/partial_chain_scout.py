"""Scout multiple invariant partial restrictions from the strongest sixth-stage tag set."""
from collections import defaultdict,Counter
import json,sys
from five_cut_transport import HERE,get_seed,labels,symbolic,construct_prefix,cut_recipe
from six_cut_partial_scout import find
from replay_partial_cut import partial_cut


def fix_id(i,d):return (i//d,5 if i%d==d-1 else i%d)


def init(d,b):
    S,_=get_seed();C=cut_recipe(d,S);w=construct_prefix(d,C)
    R=[list(range(2*d)) for _ in range(3)]
    for i in C:
        a,c,_=i['cut'];R[a].pop(c)
    return w,R


def apply(d,w,R,K):
    a,b,md=K['cut'];role=(a+1)%3 if md=='row' else (a-1)%3
    cols=[R[role].index(q) for q in K['fixed_col_original']];cols += [k for k,q in enumerate(R[role]) if q//d in K['ordinary_colours'] and 5<=q%d<d-1]
    w=partial_cut(w,a,b,md,K['pivots'],cols);R=[x.copy() for x in R];R[a].pop(b)
    return w,R


def explore(d,w,R,passes):
    L=labels(d);T=[symbolic(L[i],d) for i in map(int,w.ids)];G=defaultdict(list)
    for i,t in enumerate(T):G[t].append(i)
    out=[]
    for a in range(3):
        for c,i in enumerate(R[a]):
            if 5<=i%d<d-1:continue
            for mode in ('row','col'):
                res=find(w,T,G,d,a,c,mode,R,passes)
                if res:
                    print('option',res['cut'],'original',res['original'],'shape',res['shape'],'rank',res['rank'],
                          'direct',res['direct_deaths'],'pivots',res['full_pivot_count'],'ordinary',res['ordinary_colours'],flush=True)
                    out.append(res)
    return sorted(out,key=lambda x:x['rank'])


def go(d,base,k):
    w,R=init(d,base);u=json.load(open(HERE/f'six-cut-partial-scout-d{d}.json'));seq=[u['results'][base]]
    w,R=apply(d,w,R,seq[0]);assert w.rank==seq[0]['rank'];print('start',d,w.shape,w.rank,flush=True)
    for r in range(k):
        out=explore(d,w,R,1);(HERE/f'partial-chain-d{d}-from{base}-stage{7+r}.json').write_text(json.dumps(dict(d=d,base=w.rank,prior=seq,results=out),indent=2))
        if not out:break
        w,R=apply(d,w,R,out[0]);assert out[0]['rank']==w.rank
        seq.append(out[0]);print('continued',w.shape,w.rank,flush=True)

if __name__=='__main__':go(int(sys.argv[1]) if len(sys.argv)>1 else 9,int(sys.argv[2]) if len(sys.argv)>2 else 0,int(sys.argv[3]) if len(sys.argv)>3 else 2)
