#!/usr/bin/env python3
"""Find sparse mod-four representatives of a fixed KM binary skeleton, optionally after shared-index shears."""
from complete_km import *
from random import Random
from collections import Counter

def share(F,p,i,j,s):
    G=[[f.copy() for f in t] for t in F];q=(p+1)%3
    for A,B in ((t[p],t[q]) for t in G):
        for k in range(4):
            A[4*k+j]+=s*A[4*k+i]
            B[4*i+k]-=s*B[4*j+k]
    return G
def restore(F,ops):
    for p,i,j,s in reversed(ops):F=share(F,p,i,j,-s)
    return F
def shade(F):
    return [[[v%4 for v in f] for f in row] for row in F]
def score(F):
    # Even extra factor can be divided by 2 as its support is in the correction.
    return sum((((v>>1)&1) if not lowwords(f) else (v&1)) for row in F for f in row for v in f)
def optimize(F,trials=60):
    R=Random(1701519)
    best=(score(F),F,[])
    for run in range(trials):
        T=F if run%3 else best[1]
        ops=[] if run%3 else list(best[2]);scoreT=score(T)
        for k in range(12):
            if k<5 and run:
                p=R.randrange(3);i,j=R.sample(range(4),2);s=R.choice((1,-1))
                T=shade(share(T,p,i,j,s));ops.append((p,i,j,s));scoreT=score(T);continue
            local=(scoreT,T,None)
            for p in range(3):
                for i in range(4):
                    for j in range(4):
                        if i==j:continue
                        C=shade(share(T,p,i,j,1));val=score(C)
                        if val<local[0]:local=(val,C,(p,i,j,1))
            if local[2] is None:break
            scoreT,T,op=local;ops.append(op)
        if scoreT<best[0]:
            best=(scoreT,T,ops);print('new binary minimum',scoreT,'moves',len(ops),flush=True)
    return best

def odd_representative(F,trials=50):
    shape=(16,16,16);B0=[tuple(lowwords(f) for f in t) for t in F]
    J=list(jacobian(B0,shape));target=sum(int(t)<<i for i,t in enumerate(full_tensors(F)[1]))
    C=native=B0[:47];R=residual(native,shape,target)
    extra=[]
    for row in F[47:]:
        t=[]
        for f in row:
            t.append(lowwords(f) if lowwords(f) else lowwords([v//2 for v in f]))
        assert all(t);extra.append(tuple(t))
    raw=[[unpack(v) for v in row] for row in native]
    for row in F[47:]:
        raw.append([[v%4 if not lowwords(f) else v%2 for v in f] for f in row])
    R^=xor_words(rank1(*x,shape) for x in extra)
    odd=[j for j in range(len(J)) if (B0[j//48][(j//16)%3]>>(j%16))&1]
    even=[j for j in range(len(J)) if j not in set(odd) and J[j]]
    fixed=system(J[i] for i in odd)
    Q=BinaryQuotient.build((J[i] for i in odd),4096,R);P=[Q.project(J[i]) for i in even]
    rng=Random(1257);best=None
    for t in range(trials):
        order=list(range(len(even)));rng.shuffle(order)
        h=solve(system(P[j] for j in order), Q.target);assert h is not None
        a=[even[order[j]] for j in bits(h)]
        norm=len(a)
        if best and norm>=best[0]:continue
        L=R^xor_words(J[i] for i in a);u=solve(fixed,L);assert u is not None
        b=[odd[i] for i in bits(u)]
        H=add_digit(raw,1,sum(1<<j for j in a+b))
        counts,T=full_tensors(H);assert not any((x-y)%4 for x,y in zip(counts,T))
        best=(norm,H)
        print('new even-bit count',norm,'binary',sum(v&1 for row in H[:47] for f in row for v in f),flush=True)
    return best
if __name__=='__main__':
    F=read('km50_candidate001_mod4.json')['terms']
    M=score(F);G=F;ops=[]
    if '--shear' in sys.argv:M,G,ops=optimize(F,15)
    W,H=odd_representative(G,30)
    assert [tuple(lowwords(f) for f in row) for row in restore(H,ops)[:47]]==get()[1]
    n=2 if '--shear' in sys.argv else 3
    write(f'km50_candidate{n:03d}_mod4.json',{'terms':H,'even_perturbation_count':W,'binary_score':M,'ops':ops})
