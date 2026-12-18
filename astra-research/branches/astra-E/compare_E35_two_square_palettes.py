"""Compare exact common terms of even LITA and odd LITA after all defect restrictions."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from time import perf_counter
from math import gcd
import gzip,sys,json
from five_cut_transport import HERE,ROOT,construct,labels
from verify_odd_LITA_uniform_orbit_samples import trace
from merge_weighted_pairs_exact import load,read,norm


def as_key(w,U):
    V=[]
    for t in U:
        q,c=norm(tuple(t));V.append(q);w*=c
    return tuple(V),w

def even(n):
    d=n//2;U=construct.read_lita(ROOT/'.local/ref/lita.py');P,Q=construct.basis(d);L=[[(j,int(v)) for j,v in enumerate(r) if v] for r in P];K=[[(j,int(v)) for j,v in enumerate(r) if v] for r in Q];E=defaultdict(list)
    for (g,(a,b,c)) in zip(labels(d),construct.square_terms(U,n),strict=True):
        W=[];s=F(1)
        for p,q in (a,b,c):
            X=defaultdict(int)
            for i,z in p.items():
                i,j0=divmod(i,n)
                for (u,p0),(v,q0) in product(L[i],K[j0]):X[u*n+v]+=z*p0*q0
            W.append(tuple((i,x) for i,x in sorted(X.items()) if x));s/=q
        V,w=as_key(s,W);E[V].append((w,g));
    return E

def odd(n):
    d=n//2;N=n+1;U=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True);U._check_dimension=lambda n:None;ctx=U._Coordinates(N);views=(U._View(ctx),)*3;X=[]
    for f,J in trace(U,d):
        for t,E in zip(J,f(ctx,views),strict=True):
            if not all(E) or t[0]=='column' or t[0]=='boundary' and t[2] in (18,19,20):continue
            X.append(t)
    p=next(HERE.glob(f'{n}x{n}x{n}_m*_Q_odd_LITA_defect_crop.txt.gz'))
    with gzip.open(p,'rt') as f:sh,k=load(f);assert sh==(n,n,n) and len(X)==k;return [(t,as_key(*read(L))) for t,L in zip(X,f,strict=True)]

def run(n):
    start=perf_counter();A=even(n);B=odd(n);D=Counter();E=Counter();F0=[]
    for t,(U,w) in B:
        if U not in A:E[t[0]]+=1;continue
        k=next((k for v,k in A[U] if v==w),None)
        if k is None:F0.append((t,str(w),[(str(v),g) for v,g in A[U]]));continue
        D[t[0],k[0]]+=1
    print('common terms',dict(D),'odd unmatched',dict(E),'projective only',len(F0),'seconds',round(perf_counter()-start,1),flush=True)
    (HERE/f'E35-even-odd-decomp-shared-terms-n{n}.json').write_text(json.dumps(dict(n=n,common=[(*k,v) for k,v in sorted(D.items())],unmatched=dict(E),projective_only=F0[:100]),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
