"""Exact best raw term-kills by a single additional two-sided hyperplane cut."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from io import BytesIO
from pathlib import Path
from time import perf_counter
from itertools import product
import gzip,sys,json,math
from merge_weighted_pairs_exact import load,read,normalize,norm
p=Path(__file__).resolve().parent

def rankone(V,r,c):
    g=defaultdict(dict)
    for i,x in V:a,b=divmod(i,c);g[a][b]=x
    if not g:return None
    u=dict();v=None
    for a,h in g.items():
        Q,s=norm(tuple(sorted(h.items())))
        if v is not None and Q!=v:return None
        v=Q;u[a]=s
    return norm(tuple(sorted(u.items())))[0],v

def dot(x,y):
    V=dict(y);return sum(a*V.get(i,0) for i,a in x)

def run(path):
    t0=perf_counter();S=[]
    with gzip.open(path,'rt') as f:
        h=load(f);S=[int(v) for v in h[0]];T=[read(L) for L in f]
    R=[]
    for ax in range(3):
        legA=ax;legB=(ax-1)%3;A=defaultdict(set);B=defaultdict(set)
        for i,(w,V) in enumerate(T):
            X=rankone(V[legA],S[ax],S[(ax+1)%3]);Y=rankone(V[legB],S[legB],S[ax]);
            if X:A[X[0]].add(i)
            if Y:B[Y[1]].add(i)
        SA=sorted(A,key=lambda k:-len(A[k]));SB=sorted(B,key=lambda k:-len(B[k]));best=0;records=[]
        for a in SA:
            if len(A[a])+len(B[SB[0]])<best:break
            for b in SB:
                if len(A[a])+len(B[b])<best:break
                if not dot(a,b):continue
                w=len(A[a]|B[b]);
                if w>best:records=[];best=w
                if w==best:records.append(dict(a=a,b=b,da=len(A[a]),db=len(B[b]),union=w,shape=[d-int(i==ax) for i,d in enumerate(S)]))
        R.append(dict(axis=ax,dirs=[len(SA),len(SB)],maximum=best,candidates=records[:12],bestcount=len(records)));print(ax,S,'dirs',len(SA),len(SB),'maximum',best,'shape',records[0]['shape'],'candidates',len(records),'sec',round(perf_counter()-t0,1),flush=True)
    (p/(Path(path).name.removesuffix('.txt.gz')+'-E37-direct-hyperplane-scout.json')).write_text(json.dumps(dict(shape=S,rank=len(T),axes=R),indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1])
