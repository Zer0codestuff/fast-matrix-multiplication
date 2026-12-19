"""Enumerate finite binary Gorenstein quotient models for integral six-cube functionals."""
from itertools import product,combinations_with_replacement
from functools import reduce
from operator import xor
from collections import Counter
import argparse,json
from pathlib import Path
from fmm_binary_cyclic_diagonal_template import bits,rankrows
from fmm_binary_cyclic_five_regular_models import signature

def apply(V,x):return reduce(xor,(V[i] for i in bits(x)),0)

def stretched(n,e,tag):
    r=n-e;T=[[0]*n for _ in range(n)]
    for i in range(n):T[i][0]=T[0][i]=1<<i
    for i,j in product(range(1,r+1),repeat=2):
        T[i][j]=(1<<(i+j)) if i+j<=r else 0
    Y=range(r+1,n)
    for i,j in product(Y,repeat=2):
        if tag==0 and i==j:T[i][j]=1<<r
        if tag==1 and (i-r-1)^1==(j-r-1):T[i][j]=1<<r
    return tuple(tuple(r) for r in T)

def h1221():
    pairs=[(1,1),(1,2),(2,2)]
    for k in range(1,8):
        omitted=k.bit_length()-1
        other=[j for j in range(3) if j!=omitted]
        M=[0]*3
        M[other[0]]=8;M[other[1]]=16;M[omitted]=apply(M,k^(1<<omitted))
        for p,q in product(range(1,4),repeat=2):
            if p==q:continue
            for z in range(2):
                T=[[0]*6 for _ in range(6)]
                for i in range(6):T[i][0]=T[0][i]=1<<i
                for l,(i,j) in enumerate(pairs):T[i][j]=T[j][i]=M[l]^((z<<5) if l==omitted else 0)
                for i,v in enumerate((p,q),1):
                    for j in (3,4):T[i][j]=T[j][i]=(v>>(j-3)&1)<<5
                def mul(a,b):return reduce(xor,(T[i][j] for i,j in product(bits(a),bits(b))),0)
                if any(mul(T[i][j],1<<l)!=mul(1<<i,T[j][l]) for i,j,l in product(range(1,6),repeat=3)):continue
                yield tuple(tuple(r) for r in T)

def locals(n):
    if n==1:yield ((1,),);return
    yield stretched(n,1,0)
    # e>=2 and socle degree r=n-e>=2 other than Hilbert function (1,2,2,1).
    for e in range(2,n-1):
        for tag in range(1+((e-1)%2==0)):yield stretched(n,e,tag)
    if n==6:yield from h1221()

def concat(A,B):
    a=len(A);b=len(B)
    return tuple(tuple(r)+(0,)*b for r in A)+tuple((0,)*a+tuple(x<<a for x in r) for r in B)

def algebras():
    # Up to two residue clusters; three pairs are dealt with separately.
    for n in (5,6):
        for T in locals(n):yield (T,1,(n,))
        for a in range(1,n//2+1):
            b=n-a
            for A,B in product(locals(a),locals(b)):
                yield concat(A,B),1|(1<<a),(a,b)

def spaces(n,one):
    yield [1<<i for i in range(n)]
    if n!=6:return
    for d in range(1,1<<n):
        if (d&one).bit_count()%2:continue
        p=(d&-d).bit_length()-1
        yield [(1<<i)^((1<<p)*(d>>i&1)) for i in range(n) if i!=p]

def models():
    seen=set()
    for T,one,desc in algebras():
        n=len(T)
        def mul(a,b):return reduce(xor,(T[i][j] for i,j in product(bits(a),bits(b))),0)
        M=[[mul(a,b) for b in range(1<<n)] for a in range(1<<n)]
        C=[[mul(a,M[b][b]) for b in range(1<<n)] for a in range(1<<n)]
        for E in spaces(n,one):
            d=len(E)
            G=[apply(E,e) for e in range(1<<d)]
            have=set(G);expanded=set(G)
            for x,y in product(E,repeat=2):
                z=M[x][y]
                if z not in have:
                    expanded=set(range(1<<n));break
            if len(expanded)<1<<n:continue
            Sq=[M[x][x] for x in E]
            X3=[[tuple(M[M[x][y]][z] for z in E) for y in E] for x in E]
            for f in range(1,1<<n):
                val=[(a&f).bit_count()%2 for a in range(1<<n)]
                if rankrows(sum(val[T[i][j]]<<j for j in range(n)) for i in range(n))!=n:continue
                ten=None
                for elli,ell in enumerate(G):
                    H=[M[ell][x] for x in E]
                    if any(val[M[ell][a^b]] for a,b in zip(Sq,H)):continue
                    B=[sum(val[M[u][y]]<<j for j,y in enumerate(E)) for u in H]
                    rr=rankrows(B)
                    if rr<5:continue
                    D=[sum(val[M[a^b][y]]<<j for j,y in enumerate(E)) for a,b in zip(Sq,H)]
                    if ten is None:ten=sum(val[X3[i][j][k]]<<(d*d*i+d*j+k) for i,j,k in product(range(d),repeat=3))
                    key=(d,elli,tuple(B),tuple(D),ten)
                    if key not in seen:
                        seen.add(key);yield dict(d=d,ell=elli,B=B,F=D,T=ten,rank=rr,signature=signature(D,d),clusters=desc)

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    X=list(models());C=Counter((q['d'],q['rank'],tuple(q['signature'])) for q in X)
    Path(a.out).write_text(json.dumps(dict(histogram=[(k,v) for k,v in sorted(C.items())],models=X),separators=(',',':')))
    print('algebra models',len(list(algebras())),'unique compatible tensors',len(X))
    for k,v in sorted(C.items()):print(k,v)
