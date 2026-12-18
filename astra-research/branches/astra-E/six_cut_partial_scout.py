"""Invariant partial fills: use a subset of fixed columns and 0,1,2 full ordinary colours."""
from collections import defaultdict,Counter
from itertools import combinations
from pathlib import Path
import json,sys
import numpy as np
from five_cut_transport import get_seed,labels,symbolic,construct_prefix,cut_recipe
from six_cut_scout import split,insert,inverse_prime,P
HERE=Path(__file__).resolve().parent


def mod_cut_rank(w,axis,coord,mode,B,rows,cols,alive):
    y=axis if mode=='row' else (axis-1)%3;Y=w.factors[y]
    if mode=='col':Y=Y.transpose(0,2,1)
    Z=Y[:,np.arange(Y.shape[1])!=coord,:].reshape(w.rank,-1)%P;B=B[:,cols]%P
    I=inverse_prime(B[rows]);E=(I@Z[rows])%P;D=(Z-B@E)%P
    g=alive&np.any(D!=0,axis=1)
    return int(g.sum()),g


def find(w,T,groups,d,axis,c,mode,R,PASSES,mark=None):
    B,alive,good,C,nn=split(w,T,axis,c,mode);M=d-6-int(mark is not None);yrole=(axis+1)%3 if mode=='row' else (axis-1)%3
    to=R[yrole];ordinary=[[j for j,k in enumerate(to) if k//d==colour and 5<=k%d<d-1 and k%d!=mark] for colour in range(2)]
    fixed_cols=[j for j,k in enumerate(to) if k%d<5 or k%d==d-1 or k%d==mark];assert len(ordinary[0])==len(ordinary[1])==M
    one=[[i for i in v if good[i]][:M] for tag,v in groups.items() if len(v)==M and sum(x[:1]=='v' for x in tag[1])==1]
    one=[v for v in one if len(v)==M];fixed=[v[0] for tag,v in groups.items() if len(v)==1 and not any(x[:1]=='v' for x in tag[1]) and good[v[0]]]
    order=lambda i:(-(100*int(alive[i])+int(C[i])),int(nn[i]),i)
    one.sort(key=lambda v:order(v[0]));fixed.sort(key=order)
    best=None
    for chosen in ((),(0,),(1,),(0,1)):
        k=len(chosen);ordcols=[h for cc in chosen for h in ordinary[cc]];J=ordcols+fixed_cols;W=B[:,J]%P
        done=0;seen=set()
        for comb in combinations(one[:40],k):
            sel=[i for v in comb for i in v]; Z={}
            if not all(insert(W[i],Z) for i in sel):continue
            for i in fixed:
                if insert(W[i],Z):sel.append(i)
            if not sel:continue
            A=W[sel];basis={};cols=[]
            for i,j in enumerate(J):
                b=insert(A[:,i],basis)
                if i<len(ordcols) and not b:break
                if b:cols.append(j)
                if len(cols)>=len(sel):break
            if len(cols)!=len(sel):continue
            assert set(ordcols)<=set(cols)
            signs=tuple(T[i] for i in sel)
            if signs in seen:continue
            seen.add(signs)
            rank,g=mod_cut_rank(w,axis,c,mode,B,sel,cols,alive)
            if best is None or rank<best['rank']:
                shape=list(w.shape);shape[axis]-=1
                dead=defaultdict(Counter)
                xp=(axis-1)%3 if mode=='row' else axis;yp=axis if mode=='row' else (axis-1)%3
                for t,n,b in zip(T,g,alive):dead[t][-1 if n else yp if b else xp]+=1
                assert all(len(q)==1 for q in dead.values())
                dd=[(t,next(iter(q)),sum(q.values())) for t,q in sorted(dead.items()) if -1 not in q]
                best=dict(rank=rank,cut=[axis,c,mode],original=R[axis][c],shape=shape,full_pivot_count=len(sel),
                          direct_deaths=int((~alive).sum()),pivot_tags=sorted(set(signs)),pivots=list(map(int,w.ids[sel])),
                          ordinary_colours=chosen,fixed_col_original=[to[j] for j in cols if j in fixed_cols],death_seed=dd)
            done+=1
            if done>=PASSES:break
    return best


def run(d,passes=2):
    S,_=get_seed();C=cut_recipe(d,S);w=construct_prefix(d,C);L=labels(d);T=[symbolic(L[i],d) for i in map(int,w.ids)]
    G=defaultdict(list)
    for i,t in enumerate(T):G[t].append(i)
    R=[list(range(2*d)) for _ in range(3)]
    for k in C:
        a,b,_=k['cut'];R[a].pop(b)
    out=[]
    print('start',d,w.shape,w.rank,flush=True)
    for a in range(3):
        for c,i in enumerate(R[a]):
            if 5<=i%d<d-1:continue
            for mode in ('row','col'):
                res=find(w,T,G,d,a,c,mode,R,passes)
                if res:
                    print('option',res['cut'],'original',res['original'],'shape',res['shape'],'rank',res['rank'],
                          'direct',res['direct_deaths'],'pivots',res['full_pivot_count'],'ordinary',res['ordinary_colours'],flush=True)
                    out.append(res)
        out.sort(key=lambda x:x['rank']);(HERE/f'six-cut-partial-scout-d{d}.json').write_text(json.dumps(dict(d=d,base=w.rank,results=out),indent=2))
    return out

if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 9,int(sys.argv[2]) if len(sys.argv)>2 else 1)
