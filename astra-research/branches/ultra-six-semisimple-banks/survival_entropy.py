#!/usr/bin/env python3
"""Find and certify label-survival rates for type-class restrictions of exact formulas."""
from spectral_atlas import load,e,Q
from pathlib import Path
import argparse
from collections import Counter
from itertools import product
import subprocess,math,json,sys,hashlib
from decimal import Decimal as DD
OUT=Path(__file__).resolve().parent
E=OUT.parent/'ultra-six-exterior-compiler';sys.path.insert(0,str(E))
from lita_drift_independent_v2 import point,plus,minus,times,powi,sums,serialize


def kit(d,T):
    return [[tuple(divmod(j,d[(h+1)%3])for j in U)for h,U in enumerate(V)]for w,*V in T]


def tape(d,T):
    out=[' '.join(map(str,(*d,len(T))))]
    for V in T:out.append(' '.join(str(x)for U in V for x in [len(U),*(y for z in U for y in z)]))
    return '\n'.join(out)+'\n'


def offsets(d):
    v=tuple(d[h]for j in range(3)for h in (j,(j+1)%3));out=[];k=0
    for u in v:out.append(k);k+=u
    return tuple(zip(out[::2],out[1::2])),k


def verify_weight_certificate(d,V,w,e,b):
    I,k=offsets(d);assert len(w)==k and e>0 and b>1
    Z=Counter(sum(max(w[a+i]+w[b+j]for i,j in U)for (a,b),U in zip(I,G))for G in V)
    Mi=[Counter(w[I[h][0]+i]+w[I[(h+2)%3][1]+i]for i in range(d[h]))for h in range(3)]
    t=e/3;N=sums([times(point(c),powi(b,point(k)))for k,c in Z.items()]);D=point(1)
    Q0=[]
    for F in Mi:
        G=sums([times(point(c),powi(b,point(Q(k)/t)))for k,c in F.items()]);Q0.append(G)
        # Interval exponent t: Decimal correctly-rounded routines + outward margin.
        from lita_drift_independent_v2 import LO,HI
        l=(LO.next_minus(LO.ln(G[0])),HI.next_plus(HI.ln(G[1])));a=times(l,point(t))
        D=times(D,(LO.next_minus(LO.exp(a[0])),HI.next_plus(HI.exp(a[1]))))
    delta=minus(N,D)
    return dict(numerator=serialize(N),denominator=serialize(D),difference=serialize(delta),strict=delta[1]<0)


def exact_type_count(d,T,L):
    """Independent exact finite type check for small sequences of product labels."""
    k=sum(L[0]);assert all(sum(r)==k for r in L)
    words=[tuple(x for x in product(range(a),repeat=k)if tuple(x.count(i)for i in range(a))==tuple(r))for a,r in zip(d,L)]
    R=[]
    for h in range(3):
        maps=[set(U[h])for U in T];q=(h+1)%3;B=set()
        for x,y in product(words[h],words[q]):
            X=[tuple(i for i,A in enumerate(maps)if (a,b)in A)for a,b in zip(x,y)]
            if all(X):B.update(product(*X))
        R.append(B)
    C=R[0]&R[1]&R[2]
    return dict(k=k,sides=list(map(len,words)),raw=len(C),alive_each=list(map(len,R)),types=len({tuple(sorted(Counter(a).items()))for a in C}))


def analyze(f,o):
    d,T=load(f)
    if not o.pinned:e.verify(d,T)
    V=kit(d,T);r=len(T)
    e0=3*math.log(r)/sum(map(math.log,d));er=e0-o.gap if o.exponent is None else o.exponent
    size=math.ceil(er*10**8);epsilon=Q(size,10**8)
    P=subprocess.run([OUT/'survival_entropy.run',str(o.iters),str(o.starts),str(float(epsilon)),str(o.seed)],input=tape(d,V),text=True,stdout=subprocess.PIPE,check=True)
    L=P.stdout.splitlines();assert L[-2].startswith('best') and L[-1].startswith('weights')
    a,b,c,*ent=L[-2].split();Z=list(map(float,L[-1].split()[1:]));score=float(c)
    print(json.dumps(dict(source=f.name,dims=list(d),source_rank=r,source_sha256=hashlib.sha256(f.read_bytes()).hexdigest(),base_rate=e0,target=float(epsilon),log_ratio=score,entropy=list(map(float,ent)))),flush=True)
    if score<-.00001:
        # Positive lattice weights and rational exponent; the floating optimiser only proposes them.
        for q in (10000,5000,1000):
            b=Q(q+1,q);w=tuple(round(z/math.log1p(1/q))for z in Z)
            result=verify_weight_certificate(d,V,w,epsilon,b)
            result.update(source=f.name,exponent=str(epsilon),base=str(b),weights=w,source_rank=r)
            if result['strict']:
                print(json.dumps(result),flush=True);return
        print(json.dumps(dict(source=f.name,unresolved_floating_margin=True)),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('paths',nargs='+',type=Path);a.add_argument('--seed',type=int,default=418901);a.add_argument('--starts',type=int,default=18);a.add_argument('--iters',type=int,default=1300)
    a.add_argument('--pinned',action='store_true');a.add_argument('--gap',type=float,default=.0001);a.add_argument('--exponent',type=float);o=a.parse_args()
    for f in o.paths:analyze(f,o)
