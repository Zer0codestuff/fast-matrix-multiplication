"""Exact flattening ranks for other five-term boundary-bridge packets."""
from itertools import product
import json
from five_cut_symbolic import co,init,zero,one
from partial_chain_symbolic import terminal_coords,HERE

SLOTS=(0,14,16,15,23)


def basis(rows,n):
    B={};chosen=[]
    for key,v in rows:
        w=list(v)
        for k,r in sorted(B.items()):
            c=w[k]
            if c:w=[a-c*b for a,b in zip(w,r)]
        u=next((k for k,a in enumerate(w) if a),None)
        if u is None:continue
        c=w[u];B[u]=[a/c for a in w];chosen.append((key,v,str(c)))
        if len(B)==n:break
    return chosen


def source(v,z):
    tags=[('boundary',(v,),k) for k in SLOTS]
    for a,b in terminal_coords(tags[0],z,[set(),set(),set()]):yield (a,b),[co(5,z,q,a,b) for q in tags]


def run():
    init(5);out=[]
    for v in range(7):
        I=[basis(source(v,j),5) for j in range(3)]
        W=basis((((a,b),[x*y for x,y in zip(u,z)]) for (a,u,_),(b,z,_) in product(I[1],I[2])),5)
        rec=dict(vertex=v,factor_span_ranks=[len(i) for i in I],paired_span_rank=len(W),
                 full_rank_five_flattening_to_A=len(I[0])==len(W)==5,
                 factor_pivots=[[(k,c) for k,_,c in b] for b in I],pair_pivots=[(k,c) for k,_,c in W]);out.append(rec)
        print(v,rec['factor_span_ranks'],rec['paired_span_rank'],rec['full_rank_five_flattening_to_A'],flush=True)
    (HERE/'boundary-bridge-flattening-scout.json').write_text(json.dumps(out,indent=2))

if __name__=='__main__':run()
