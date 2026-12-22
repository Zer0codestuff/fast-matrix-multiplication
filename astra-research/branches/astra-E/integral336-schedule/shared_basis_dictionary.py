#!/usr/bin/env python3
"""Select exact leaf bases by the size of their shared gate-dependency union."""
from pathlib import Path
import random,json,sys,hashlib
from flat_baseline import read,check_whole
from hierarchical import data,choices,local_variants,cost,sparse,rnorm
from shear_input_basis import greedy,tform,pre_tape
from linear import cse,multiply_tapes,reverse,validate,transpose_rows

def dependencies(t):
    x=[0]*(t['inputs']+1)
    for i,(a,b) in enumerate(t['gates']):
        x.append(x[abs(a)]|x[abs(b)]|(1<<i))
    return [x[abs(i)] for i in t['outputs']]

def selection(opts,mask,starts):
    best=None
    for init in starts:
        seq=list(init)
        for _ in range(25):
            changed=False
            suffix=[0]*(len(opts)+1)
            for i in range(len(opts)-1,-1,-1):suffix[i]=suffix[i+1]|mask[i][seq[i]][0]
            prev=0
            for i,oo in enumerate(opts):
                rest=prev|suffix[i+1]
                cur=seq[i]
                def score(k):
                    pm,lc=mask[i][k]
                    return ((pm|rest).bit_count()+lc, k!=cur)
                k=min(range(len(oo)),key=score)
                if cur!=k:seq[i]=k;changed=True
                prev|=mask[i][k][0]
            if not changed:break
        bk=(prev.bit_count()+sum(mask[i][k][1] for i,k in enumerate(seq)),sum(mask[i][k][1] for i,k in enumerate(seq)))
        if best is None or bk<best[0]:best=(bk,seq)
    return best

def attempt(prep,local,leg,hist,mode,weight,tr):
    choices0=[local_variants(B,L) for B,L in zip(prep,local)]
    keys=sorted({rnorm(row) for c in choices0 for X,Y in c for row in X})
    if not keys[0] or not any(keys[0]): raise ValueError('zero basis row')
    idx={v:i for i,v in enumerate(keys)}
    # Let the optimizer choose 4 producer wires per slot from the globally shared bank.
    M=sparse(tform(keys,hist))
    if tr:T=reverse(cse(transpose_rows(M,64),len(M),mode,weight,normalize=2))
    else:T=cse(M,64,mode,weight,normalize=2)
    W=dependencies(T)
    stats=[]
    coords=[]
    for opts in choices0:
        rr=[]
        ss=[]
        for X,Y in opts:
            vv=[idx[rnorm(r)] for r in X]
            w0,w1,w2,w3=(W[j] for j in vv);q=w0|w1|w2|w3
            ss.append((q,sum(map(cost,Y))))
            rr.append([(j,1 if list(keys[j])==r else -1) for j,r in zip(vv,X)])
        stats.append(ss);coords.append(rr)
    rng=random.Random(33648+3*leg+mode+weight+int(tr)*11)
    first=[min(range(len(r)),key=lambda j:r[j][0].bit_count()+r[j][1]) for r in stats]
    by_local=[min(range(len(r)),key=lambda j:sum(map(cost,choices0[i][j][0]+choices0[i][j][1])))for i,r in enumerate(stats)]
    inits=[first,by_local,*[[rng.randrange(len(r)) for r in stats] for _ in range(24)]]
    score,seq=selection(choices0,stats,inits)
    d=[]
    prep_selected=[]
    for i,k in enumerate(seq):
        Z=choices0[i][k][1]
        ids=coords[i][k]
        prep_selected+=list(choices0[i][k][0])
        for r in Z:
            q={}
            for (j,sign),c in zip(ids,r):
                if c:q[j]=sign*c
            d.append(q)
    U=cse(d,len(M),2,2,normalize=2)
    Z=multiply_tapes(multiply_tapes(pre_tape(64,hist),T),U)
    if leg==2:Z=reverse(Z)
    inf=dict(history=len(hist),pair_mode=mode,weight=weight,reversed_bank=tr,union_objective=score,
             dictionary_forms=len(M),gate_count=len(Z['gates']),selected_basis_indices=seq)
    # A fresh compilation of only the selected bases can outperform pruning the full bank.
    Z0=sparse(tform(prep_selected,hist))
    if tr:Q=reverse(cse(transpose_rows(Z0,64),len(Z0),mode,weight,normalize=2))
    else:Q=cse(Z0,64,mode,weight,normalize=2)
    D0=[{4*i+j:c for j,c in r.items()} for i,k in enumerate(seq) for r in sparse(choices0[i][k][1])]
    U0=cse(D0,len(Z0),2,2,normalize=2)
    V=multiply_tapes(multiply_tapes(pre_tape(64,hist),Q),U0)
    if leg==2:V=reverse(V)
    if len(V['gates'])<len(Z['gates']):
        inf.update(gate_count=len(V['gates']),recompiled_selected=True)
        return V,inf
    return Z,inf

def main():
    for s in map(int,sys.argv[1:] or [1047]):
        src,sha=read(s);pre,dec,osh=data(s)
        U,V,W=map(list,zip(*src));rows=[U,V,transpose_rows(W,64)];print(s,flush=True)
        best=[];info=[]
        for a in range(3):
            start=choices(pre[a],dec[a],'min-local')
            source=[d for y,_ in start for d in sparse(y)]
            hist=[[],greedy(source,64,44,1,False)]
            T=None;I=None;search=[]
            for h in hist:
                for mode,weight,tr in [(1,2,False),(2,2,False),(2,4,False),(2,2,True),(2,4,True)]:
                    z,i=attempt(pre[a],dec[a],a,h,mode,weight,tr);validate(z,rows[a]);search.append(i)
                    if I is None or i['gate_count']<I['gate_count']:
                        T,I=z,i;print(a,{k:v for k,v in i.items() if k!='selected_basis_indices'},flush=True)
            best.append(T);info.append(I)
            f=Path(__file__).with_name(f'bank-{s}-leg{a}.json')
            f.write_text(json.dumps(search,separators=(',',':'))+'\n')
        check_whole(src,sha,*best,dict(method='global branch-dictionary gate reuse and local basis selection',perleg=info,outersha=osh),Path(__file__).with_name(f'bank-{s}-certified.json'))
if __name__=='__main__':main()
