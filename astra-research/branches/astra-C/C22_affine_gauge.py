"""Optimize rank in a one-dimensional pair kernel beyond zeroing pivot rows.
If two products share another factor, an entire affine line of free gauges can
coalesce them. Enumerate intersections and make all resulting checks over Q.
"""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from random import Random
import json,sys
import numpy as np
from C22_pair_optimize import BASE,PRIMES,extract,wire_read,external_scan
from lita_exact_block_rank import dense,normalize,add,compress,write

def canon(x):return tuple(sorted((k,F(v)) for k,v in x.items() if v))
def scale(x,a):return {i:v*a for i,v in x.items() if v*a}
def diff(a,b):x=a.copy();add(x,b,-1);return x

def line(a,b):
    if not b:return
    u=min(b);z=scale(b,1/F(b[u]));w=a.copy();add(w,z,-w.get(u,0));return canon(w),canon(z)

def interact(A,B):
    a,v=map(dict,A);b,w=map(dict,B);z=diff(b,a);p=min(v)
    t=next((k for k in sorted(v.keys()|w.keys()) if v[p]*w.get(k,0)!=v.get(k,0)*w.get(p,0)),None)
    if t is None:return
    det=v[p]*w.get(t,0)-v.get(t,0)*w.get(p,0)
    i=(z.get(p,0)*w.get(t,0)-z.get(t,0)*w.get(p,0))/det
    j=(v.get(t,0)*z.get(p,0)-v[p]*z.get(t,0))/det
    A0=a.copy();B0=b.copy();add(A0,v,i);add(B0,w,j)
    return canon(A0) if A0==B0 else None

def affected(D,axis,V):
    free={i:{k:v*D[i][0] for k,v in dense(D[i][axis+1]).items()} for i in V}
    points=defaultdict(set)
    for i,u in free.items():points[canon(scale(u,1/V[i]))].add(i)
    obs=defaultdict(set);cnt=Counter()
    for ax in [k for k in range(3) if k!=axis]:
        H=defaultdict(list);b=3-axis-ax
        for i,u in enumerate(D):H[normalize(dense(u[ax+1]))[0]].append(i)
        for g,ids in enumerate(H.values()):
            if len(ids)<2 or not any(i in V for i in ids):continue
            for i,j in combinations(ids,2):
                x,y=V.get(i,0),V.get(j,0)
                if not x and not y:continue
                if normalize(dense(D[i][b+1]))[0]==normalize(dense(D[j][b+1]))[0]:continue
                a=free.get(i) if x else {k:q*D[i][0] for k,q in dense(D[i][axis+1]).items()}
                b0=free.get(j) if y else {k:q*D[j][0] for k,q in dense(D[j][axis+1]).items()}
                if not x:a,b0=b0,a;x,y=y,x
                g0=scale(a,1/x);d=diff(scale(b0,1/y),g0) if y else b0
                o=line(g0,d)
                if o:obs[o].add((ax,g,i,j));cnt['new_group_pairs']+=1
                else:cnt['always_proportional']+=1
    return points,obs,cnt

def collect(points,obs):
    key=sorted(obs);N=len(key);dim=1+max(max([0]+[k for k,v in a]+[k for k,v in b]) for a,b in key);rng=Random(601873)
    grids=[]
    for p in (65521,65519):
        U=np.array([[rng.randrange(p) for _ in range(dim)] for _ in range(3)],dtype=np.int64)
        def f(v):
            Z=np.zeros(3,dtype=np.int64)
            for k,x in v:Z=(Z+U[:,k]*(x.numerator*pow(x.denominator,-1,p)%p))%p
            return Z
        A=np.array([f(a) for a,b in key]);B=np.array([f(b) for a,b in key]);C=np.cross(B,A)%p
        grids.append((p,f,A,B,C))
    matches=defaultdict(set);groups=[obs[k] for k in key]
    for i in range(N):
        vv=np.ones(N-i-1,dtype=bool)
        for p,f,A,B,C in grids:
            y=(C[i+1:]@B[i]-B[i+1:]@np.cross(A[i],B[i]))%p;vv&=y==0
        for h in np.flatnonzero(vv)+i+1:
            h=int(h);X=interact(key[i],key[h]);
            if X is not None:matches[X].update(groups[i]);matches[X].update(groups[h]);
    for x in points:
        vv=np.ones(N,dtype=bool)
        for p,f,A,B,C in grids:vv&=~(np.cross(f(x)-A,B)%p).any(axis=1)
        for i in np.flatnonzero(vv):
            a,d=map(dict,key[int(i)]);h=diff(dict(x),a);k=min(d);
            if scale(d,h.get(k,0)/d[k])==h:matches[x].update(groups[int(i)])
    # Generic point on each line still tests isolated line hits without an endpoint.
    for i,(a,d) in enumerate(key):
        v=dict(a);add(v,dict(d),2);matches[canon(v)].update(groups[i])
    def score(x):
        zero=points.get(x,set());cnt=len(set((ax,g) for ax,g,i,j in matches[x] if i not in zero and j not in zero))
        return len(zero)+cnt,x,cnt,len(zero)
    return sorted((score(x) for x in set(points)|set(matches)),key=lambda a:(-a[0],len(a[1]),a[1]))

def lower(D,axis,vec,pt):
    D0=[];zeros=[]
    for i,row in enumerate(D):
        if i not in vec:D0.append(row);continue
        f={k:v*row[0] for k,v in dense(row[axis+1]).items()};add(f,pt,-vec[i]);g,w=normalize(f)
        if not w:zeros.append(i);continue
        V=list(row);V[0]=w;V[1+axis]=g;D0.append(tuple(V))
    C,dc=compress(D0)
    return C,zeros,dc

def run(path,axis,tag):
    shape,D=wire_read(path);cache=[]
    for p in PRIMES:
        q=BASE/f'{path.name.removesuffix(".txt.gz")}-p{p}-kernel.json';cache.append(json.loads(q.read_text()) if q.exists() else None)
    V=external_scan(path,D)[axis] if None in cache else extract(D,axis,cache[0][axis],cache[1][axis]);assert len(V)==1,(path,axis,len(V))
    pts,L,ct=affected(D,axis,V[0]);Q=collect(pts,L);print('prospect',path.name,len(pts),len(L),len(Q),ct,[a[0] for a in Q[:16]],flush=True)
    trials=[];best=None
    for s,x,h,z in Q[:16]:
        W,K,log=lower(D,axis,V[0],dict(x));item=dict(prediction=s,group_hits=h,pivot_targets=z,zeros=K,combined=log,count=len(W));trials.append(item)
        if best is None or len(W)<len(best[0]):
            best=(W,x,item);print('better',item,flush=True)
    Y,x,it=best;name=f'{shape[0]}x{shape[1]}x{shape[2]}_m{len(Y)}_C22_affine_{tag}_Q.txt.gz';
    write(BASE/name,shape,Y)
    with (BASE/f'C-FMM-24-affine-{tag}.json').open('x') as q:json.dump(dict(input=path.name,output=name,axis=axis,trials=trials,best=it,gauge=[(i,str(z)) for i,z in x]),q,indent=2);q.write('\n')
    print(name,flush=True)

if __name__=='__main__':run(Path(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
