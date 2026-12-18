"""Exact seed and internal projective symmetries; coefficients follow Laderman 1976."""
from collections import Counter
from itertools import product, permutations, combinations
from functools import reduce
from math import gcd
import numpy as np
def vec(ix):
    a=np.zeros(9,dtype=np.int64)
    for i in ix:a[abs(i)-1]=1 if i>0 else -1
    return a.reshape(3,3)
def laderman():
    a=[(1,2,3,-4,-5,-8,-9),(1,-4),(5,),(-1,4,5),(4,5),(1,),(-1,7,8),(-1,7),(7,8),
       (1,2,3,-5,-6,-7,-8),(8,),(-3,8,9),(3,-9),(3,),(8,9),(-3,5,6),(3,-6),(5,6),(2,),(6,),(4,),(7,),(9,)]
    b=[(5,),(-2,5),(-1,2,4,-5,-6,-7,9),(1,-2,5),(-1,2),(1,),(1,-3,6),(3,-6),(-1,3),
       (6,),(-1,3,4,-5,-6,-7,8),(5,7,-8),(5,-8),(7,),(-7,8),(6,7,-9),(6,-9),(-7,9),(4,),(8,),(3,),(2,),(9,)]
    out=[(6,14,19),(1,4,5,6,12,14,15),(6,7,9,10,14,16,18),(2,3,4,6,14,16,17),
         (2,4,5,6,20),(14,16,17,18,21),(6,7,8,11,12,13,14),(12,13,14,15,22),(6,7,8,9,23)]
    terms=np.array([(vec(a[i]),vec(b[i]),vec([j+1 for j,t in enumerate(out) if i+1 in t]).T) for i in range(23)])
    T=np.einsum('iab,icd,ief->abcdef',*np.transpose(terms,(1,0,2,3)))
    E=np.zeros((3,)*6,dtype=np.int64)
    for i,j,k in product(range(3),repeat=3):
        E[i,k,k,j,j,i]=1
    assert np.array_equal(T,E)
    return terms
def prim(v):
    z=tuple(map(int,np.array(v).ravel()))
    s=reduce(gcd,z)
    if s==0:return z
    if next(x for x in z if x)<0:s=-s
    return tuple(x//s for x in z)
def det(M):
    a,b,c,d,e,f,g,h,i=map(int,np.asarray(M).ravel())
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def adj(M):
    a,b,c,d,e,f,g,h,i=map(int,np.asarray(M).ravel())
    return np.array([[e*i-f*h,c*h-b*i,b*f-c*e],[f*g-d*i,a*i-c*g,c*d-a*f],[d*h-e*g,b*g-a*h,a*e-b*d]])
def rank1(M):
    return not adj(M).any() and M.any()
def axes(V):
    A=Counter();B=Counter()
    for M in V:
        if not rank1(M):continue
        L=next(v for v in M.T if v.any()); R=next(v for v in M if v.any())
        A[prim(L)]+=1;B[prim(R)]+=1
    return A,B
def key(S):
    return tuple(prim(M) for M in S)
def transforms(P,D):
    # projective maps of first lines, preserving their weights and D dual lines.
    permset=tuple(P)
    for base in permutations(permset,4):
        U=np.array(base[:3]).T
        if det(U)==0: continue
        u=adj(U)@base[3]
        if all(u):break
    else: raise ArithmeticError("no projective frame")
    fact=np.prod(u)
    out={}
    for dest in permutations(permset,4):
        if any(P[base[j]]!=P[dest[j]] for j in range(4)):continue
        V=np.array(dest[:3]).T
        if det(V)==0:continue
        v=adj(V)@dest[3]
        if not all(v):continue
        W=V@np.diag([(fact//a)*b for a,b in zip(u,v)])@adj(U)
        if det(W)==0:continue
        W=np.array(prim(W)).reshape(3,3)
        if any(P.get(prim(W@x),0)!=w for x,w in P.items()):continue
        H=adj(W).T
        if any(D.get(prim(H@x),0)!=w for x,w in D.items()):continue
        out[tuple(W.ravel())]=W
    return list(out.values())
def autos():
    T=laderman()
    L,R=zip(*(axes(T[:,i]) for i in range(3)))
    G=[transforms(L[i],R[(i-1)%3]) for i in range(3)]
    print("line_sets",[(len(x),len(y)) for x,y in zip(L,R)],"candidates",[len(x) for x in G],flush=True)
    S={key(x):i for i,x in enumerate(T)}
    assert len(S)==23
    data={}
    for M in product(*G):
        perms=[]
        for t in T:
            U=[M[i]@t[i]@adj(M[(i+1)%3]) for i in range(3)]
            k=key(U)
            if k not in S:break
            old=T[S[k]]
            # Scale equality of the three tensor factors, covering arbitrary
            # determinants of the projectively represented basis changes.
            ratio_top=1; ratio_bot=np.prod([det(m) for m in M])
            for Uj,Oj in zip(U,old):
                s=next(j for j,x in enumerate(Oj.ravel()) if x)
                ratio_top*=Uj.ravel()[s]
                ratio_bot*=Oj.ravel()[s]
            if ratio_top!=ratio_bot:break
            perms.append(S[k])
        if len(perms)==23:data[tuple(perms)]=M
    return T,data
def orbits(P):
    seen=set();O=[]
    for i in range(len(P)):
        if i in seen:continue
        u=i;C=[]
        while u not in seen:
            C.append(u);seen.add(u);u=P[u]
        O.append(C)
    return O
if __name__=="__main__":
    T,d=autos()
    for p,M in d.items():
        print(len(p),[(len(o),[x+1 for x in o]) for o in orbits(p)],tuple(tuple(m.ravel()) for m in M))
