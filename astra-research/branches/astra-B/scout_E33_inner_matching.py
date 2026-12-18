"""Optimize diagonal matching of LITA source factors under coordinate permutations."""
from itertools import combinations
from collections import Counter,defaultdict
from pathlib import Path
from random import Random
import json,sys,gc
from lita_square_circuit import build
from complete_fmm_crop import rows
from e12_circuit import tags,canonical

gain=(0,20,34,48)
def prep(d):
    n,T,O,W,M,R=build(d)
    terms=list(tags(d));assert len(terms)==len(W)
    C=[]
    for p,(t,o) in enumerate(zip(T,O)):
        A=rows(t);candidates=[]
        for i,k in enumerate(o):
            q=A(k);s=len(q)
            if s>n:continue
            R=tuple(sorted(divmod(z,n) for z in q));a={u for u,v in R};b={v for u,v in R}
            if len(a)!=s or len(b)!=s:continue
            assert R
            candidates.append((i,R))
        print('phase',p,'supports',len(candidates),'sizes',dict(Counter(len(q) for _,q in candidates)),flush=True)
        C.append(candidates);del A;gc.collect()
    return n,len(W),C,terms

def hill(n,r,C,tries=32):
    cand=[];u0=[];adj=[defaultdict(set) for _ in range(3)]
    for p,K in enumerate(C):
        q=(p+1)%3
        for i,L in K:
            j=len(cand);cand.append((i,p,q,L));u0.append(False)
            for a,b in L:adj[p][a].add(j);adj[q][b].add(j)
    swaps=[(p,a,b,adj[p][a]|adj[p][b]) for p in range(3) for a,b in combinations(range(n),2) if adj[p][a] or adj[p][b]]
    assert swaps;R=Random(311357)
    def score(lab):
        act=u0.copy();m=[0]*r
        for j,(i,p,q,L) in enumerate(cand):
            if all(lab[p][a]==lab[q][b] for a,b in L):act[j]=True;m[i]|=1<<p
        return sum(gain[c.bit_count()] for c in m),act,m
    best=0;record=None;variants=[]
    for it in range(tries):
        lab=[list(range(n)) for _ in range(3)]
        if it:
            if it%4:lab=[list(g) for g in record[0]]
            for _ in range(1+it%10):
                p,a,b,_=R.choice(swaps);lab[p][a],lab[p][b]=lab[p][b],lab[p][a]
        value,act,m=score(lab);start=value;steps=0
        while True:
            hit=None;delta=0
            for p,a,b,adj0 in swaps:
                rows={}
                lab[p][a],lab[p][b]=lab[p][b],lab[p][a]
                for j in adj0:
                    i,p0,q,K=cand[j]
                    x=all(lab[p0][u]==lab[q][v] for u,v in K)
                    if x==act[j]:continue
                    rows[i]=rows.get(i,m[i])^(1<<p0)
                cur=sum(gain[z.bit_count()]-gain[m[i].bit_count()] for i,z in rows.items())
                lab[p][a],lab[p][b]=lab[p][b],lab[p][a]
                if cur>delta:
                    delta=cur;hit=p,a,b
            if hit is None:break
            p,a,b=hit;lab[p][a],lab[p][b]=lab[p][b],lab[p][a]
            q,act,m=score(lab);assert value+delta==q
            value=q;steps+=1
        hist=Counter(m)
        if value>best:
            best=value;record=([tuple(z) for z in lab],hist,{i:c for i,c in enumerate(m) if c})
            print('best',it,value,hist,steps,flush=True)
        variants.append((it,start,value,steps))
    return best,record,variants

if __name__=='__main__':
    d=int(sys.argv[1]) if len(sys.argv)>1 else 24;n,r,C,term=prep(d)
    best,(layout,hist,used),V=hill(n,r,C,int(sys.argv[2]) if len(sys.argv)>2 else 32)
    data=dict(d=d,inner_side=n,inner_rank=r,mask_gain=best,layout=layout,mask_counts=dict(hist),trace_rank=48*r-best,
              analytics=V,marked_terms=[(term[i],canonical(term[i],d),c) for i,c in used.items()])
    Path(f'E33-INNER-DIAGONAL-MATCHING-d{d}.json').write_text(json.dumps(data,indent=2)+'\n')
