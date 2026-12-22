#!/usr/bin/env python3
"""A two-parent signed circuit with a single exact residual CSE layer."""
from build import *
from structure import gcdrow,logical_cache
from laurent import pack
import argparse

def mesh(R,n,pen=1.0,order='prim',budget=0):
    pool=[];ix={};out=[]
    for row in R:
        v,c=gcdrow(dict(sorted(row.items())))
        if not v:out.append((-1,0));continue
        if v not in ix:ix[v]=len(pool);pool.append(dict(v))
        out.append((ix[v],c))
    m=len(pool)
    D=np.array([[r.get(i,0)for i in range(n)]for r in pool],dtype=np.int16)
    def score(A):return fweight(A,pen).sum(axis=-1)
    sizes=score(D); diag=sizes.copy()-1;from_hint=[]
    todo=set(range(m));parents={};diffs={};sched=[];cache={}
    steps={'two':0,'one':0}
    while todo:
        avail=sorted(todo)
        p=min(avail,key=lambda p:(diag[p],sizes[p],p)) if order=='prim' else min(avail,key=lambda p:(sizes[p],p))
        todo.remove(p)
        cand=from_hint[p] if from_hint else ((),D[p])
        if sched:
            # One-parent fallback is always already in the current hint list.
            j=np.asarray(sched,dtype=int)
            src=D[j]
            if budget and len(j)>budget:
                X=np.abs(src.astype(np.int32)-D[p]);Y=np.abs(src.astype(np.int32)+D[p])
                keep=np.argsort(np.minimum(score(X),score(Y)),kind='stable')[:budget]
                src=src[keep];j=j[keep]
            k=len(j)
            if k>1:
                i1,i2=np.triu_indices(k,1)
                P=src[i1];Q=src[i2]
                for x,y in itertools.product((1,-1),repeat=2):
                    K=D[p][None,:]-x*P-y*Q
                    v=score(K)+1
                    # If exact alias as sum of two, only one gate is required.
                    move=int(v.argmin())
                    if v[move]<diag[p]:
                        diag[p]=v[move];cand=(((int(j[i1[move]]),x),(int(j[i2[move]]),y)),K[move])
        parents[p],diffs[p]=cand
        if len(cand[0])==2:steps['two']+=1
        if len(cand[0])==1:steps['one']+=1
        sched.append(p)
        if not from_hint:from_hint=[((),u)for u in D]
        ii=sorted(todo)
        if not ii:continue
        plus=D[ii]-D[p];minus=D[ii]+D[p]
        vp=score(plus);vm=score(minus)
        for k,r in enumerate(ii):
            u,v=(1,plus[k]) if vp[k]<=vm[k] else (-1,minus[k])
            z=min(vp[k],vm[k])
            if z<diag[r]:diag[r]=z;from_hint[r]=(((p,u),),v)
    H=cse(rows([diffs[i]for i in range(m)]),n,2,2,normalize=2)
    T=Tape(n);ref=[0]+list(range(1,n+1))
    def z(w):return ref[abs(w)] if w>=0 else -ref[-w]
    for a,b in H['gates']:ref.append(T.add(z(a),z(b)))
    X=[0]*m
    for i in sched:
        u=z(H['outputs'][i])
        for j,s in parents[i]:u=T.add(u,s*X[j])
        X[i]=u
    V=T.prune([0 if i<0 else T.times(X[i],s)for i,s in out])
    validate(V,R)
    return V,steps

def main():
    arg=argparse.ArgumentParser();arg.add_argument('--leg',type=int,default=-1);opts=arg.parse_args()
    A=load(720)
    P0=local_source_720();factor_validate(P0,A)
    out={}
    for i,(V,n,(r,q)) in enumerate(zip(A,SIZE,BLOCKS)):
        if opts.leg not in (-1,i):continue
        C=rows(V);want=transpose_rows(C,n)if i==2 else C
        cands=[]
        def add(T,msg,rev=False):
            if i==2 and rev:T=reverse(T)
            validate(T,want);cands.append((len(T['gates']),T,msg));print(i,len(T['gates']),msg,flush=True)
        for tag in ('local-bases','structural','laurent','physical'):
            f=HERE/f'{tag}-720.json'
            if f.exists():add(json.loads(f.read_text())['stages'][i],[tag])
        for k,variant in [('zero',None),('zero',(1,2,1)),('cleared',None),('cleared',(1,3,2))]:
            E=pack(P0[i],i,k,variant)
            X,Y=prepare(E);Y=cse(Y,len(X),2,2,normalize=2)
            for pen in (0.25,1.0):
                for order in ('prim','sparse'):
                    Q,s=mesh(transpose_rows(X,n),len(X),pen,order,20)
                    T=multiply_tapes(reverse(Q),Y)
                    add(T,['two-parent',k,variant,pen,order,s],True)
        z,c=logical_cache(720,i,cands,{},'two-parent');out[i]=z
    if len(out)==3:save(720,[out[i] for i in range(3)],dict(name='two-parent'))
if __name__=='__main__':main()
