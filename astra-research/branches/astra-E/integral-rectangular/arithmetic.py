#!/usr/bin/env python3
"""Separate, exact addition logic for the rank witnesses and tested controls."""
from core import *
import sys,gzip
from witness import primary_lifts,author
sys.path.insert(0,str(HERE.parent/'integral720-schedule'))
from linear import Tape,cse,multiply_tapes,reverse,transpose_rows,validate,best_linear
from freeze import orientation,executable,actual_output
from build import basis,prepare
from structure import forest
from affine_forest import mesh
from replay import symbolic,run_linear,add4,sub4,mul4
import random

def sparse(A):return [{i:int(c)for i,c in enumerate(v.reshape(-1))if c}for v in A]
def primary_scan(P,a,n,k):
    res=[]
    for prm in [None,(1,1,1),(1,3,2)]:
        Q=P if prm is None else [basis(U,V,*prm)[:2]for U,V in P]
        V,W=prepare(Q)
        u=cse(W,len(V),2,2,normalize=2)
        q=transpose_rows(V,n)
        opts=[('cse',cse(q,len(V),2,2,normalize=2)),('forest',forest(q,len(V)))]
        if k<2000:
            s,d=mesh(q,len(V),pen=1.0,order='prim',budget=20)
            opts.append(('two parents',s))
        for mode,w in opts:
            Tfrom=multiply_tapes(reverse(w),u)
            if a==2:Tfrom=reverse(Tfrom)
            res.append((len(Tfrom['gates']),Tfrom,[prm,mode]))
            print('candidate',k,a,res[-1][0],prm,mode,flush=True)
    return min(res,key=lambda v:v[0])

def author_scan(A,s):
    res=[]
    for i,Z in enumerate(A):
        x=sparse(Z);n=s[i][0]*s[i][1]
        q=x if i<2 else transpose_rows(x,n)
        n=n if i<2 else len(Z)
        w,info=best_linear(q,n,search=[(1,2,1),(2,2,2)])
        print('public CSE',len(Z),i,len(w['gates']),info,flush=True)
        res.append((len(w['gates']),w,info))
    return res

def freeze(A,s,res,source):
    out=[z[1]for z in res];T=[]
    ds=dims(s)
    for i,t in enumerate(out):
        want=sparse(A[i])
        if i==2:want=transpose_rows(want,ds[i][0]*ds[i][1])
        validate(t,want)
    c=actual_output(out[2],[1 if a*b>0 else -1 for a,b in zip(out[0]['outputs'],out[1]['outputs'],strict=True)])
    for o in out[:2]:T.append(executable(dict(o,outputs=list(map(abs,o['outputs'])))))
    h,v=orientation(c)
    T.append(executable(c,h))
    R,U,V=(symbolic(x)for x in T)
    cols=transpose_rows(V,len(R))
    def sign(x,y):
        if x==y:return 1
        assert x=={k:-v for k,v in y.items()};return -1
    for X,Y,Z,row in zip(R,U,cols,zip(*map(sparse,A)),strict=True):
        assert sign(row[0],X)*sign(row[1],Y)*sign(row[2],Z)==1
    rng=random.Random(10711248)
    m,n,p=s
    zero=(0,0,0,0)
    for _ in range(6):
        X,Y=[[tuple(rng.randint(-6,6)for i in range(4))for j in range(a*b)]for a,b in ds[:2]]
        xa=run_linear(T[0],X,zero,add4,sub4);ya=run_linear(T[1],Y,zero,add4,sub4)
        zz=run_linear(T[2],[mul4(u,v)for u,v in zip(xa,ya,strict=True)],zero,add4,sub4)
        for i,k in itertools.product(range(m),range(p)):
            z=zero
            for j in range(n):z=add4(z,mul4(X[i*n+j],Y[j*p+k]))
            assert z==zz[i*p+k]
    c=[len(o['gates'])for o in T];q=len(R)
    info=dict(shape=s,products=q,add_sub_by_stage=c,add_sub_total=sum(c),exact_M2Z_fixtures=6,termwise_match=len(R),extra_physical_sign_gates=v,source=source,compiler_recipe=[x[2]for x in res])
    t=HERE/f'addition-schedule-{"x".join(map(str,s))}-rank{q}.json.gz'
    obj=dict(info=info,stages=dict(A=T[0],B=T[1],out=T[2]))
    t.write_bytes(gzip.compress((json.dumps(obj,separators=(',',':'))+'\n').encode(),mtime=0))
    info.update(artifact=t.name,SHA256=sh(t));print('verified',info,flush=True)
    return info
def main():
    job=int(sys.argv[1])if len(sys.argv)>1 else 0
    for x,e in primary_lifts():
        if job and e!=job:continue
        s=tuple(4*k for k in x['format'])
        src=parse(x);A,W=expanded(tuple(x['format']),src,with_maps=True);r=len(A[0])
        a=freeze(A,s,[primary_scan(P,i,sparse(A[i])and A[i][0].size,r)for i,P in enumerate(W)],
                 [x['file'],SH,sh(CAT)])
        B,s,q=author(e)
        b=freeze(B,s,author_scan(B,dims(s)),[q.name,sh(q)])
        p=HERE/f'cost-control-{e}.json';p.write_text(json.dumps([a,b],indent=2)+'\n')
        print(p,sh(p),flush=True)
if __name__=='__main__':main()
