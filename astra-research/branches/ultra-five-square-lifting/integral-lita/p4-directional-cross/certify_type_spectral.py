#!/usr/bin/env python3
"""Directed rational certificate for the type-conditioned macro pressure menu."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations,product
from pathlib import Path
import hashlib,json,sys
from certify_macro_policy import all_words
from certify_square_cross import volume
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from lita_fork_drift import add,sub,mul,inv,pow_bounds,I,isum,log_bounds,log_between_1_2,exp_bounds,out

R=Path(__file__).parent

def logr(a):
    assert a>=1
    e=a.numerator.bit_length()-a.denominator.bit_length()
    if a<2**e:e-=1
    assert e>=0 and 1<=a/Q(2)**e<2
    return add(mul(I(e),log_bounds(2)),log_between_1_2(a/Q(2)**e))
def logi(a):
    return logr(a[0])[0],logr(a[1])[1]

def cert_boxes(T,X):
    S=[p for B in X for p in product(*B)]
    assert len(S)==len(set(S)) and set(S)==all_words(T)
    return [tuple(map(len,B))for B in X]
def optlog(H,V,k):
    from collections import Counter
    P=Counter(map(tuple,V))
    return [mul(I(Q(1,k)),logi(volume(P,G)))[1]for G in H]
def funcs(e):
    t=e/3;alpha=(e-1)/2;beta=e-2
    H=((t,)*3,(beta,1,1),(alpha,1,alpha),(alpha,alpha,1))
    E=[tuple(2 if i==q else 1 for i in range(3))for q in range(3)];U=(1,1,1)
    A=[[optlog(H,[V for i,V in enumerate(E)if i!=q],1)]for q in range(3)]
    A[0].append(optlog(H,[U,U,E[0]],1))
    p=R/'k23-boxes.json'
    atlas=json.loads(p.read_bytes())
    for z in atlas:
        if tuple(z['p']) not in ((0,0),(0,0,0)) or z["want"]!=[0,1,1]:continue
        X=z["boxes"];k=z["k"]
        A[0].append(optlog(H,cert_boxes(tuple(z["p"]),X),k))
        Y=[tuple(tuple((2**k-1)-j for j in V[i])for i in (0,2,1))for V in X]
        A[0].append(optlog(H,cert_boxes(tuple(z["p"]),Y),k))
    return A,hashlib.sha256(p.read_bytes()).hexdigest()

def point(P):
    K=[list(map(Q,A))+[Q(0)]for A in P]
    K.insert(0,[Q(1)]*5)
    for i in range(4):
        p=next((k for k in range(i,4)if K[k][i]),None)
        if p is None:return
        K[i],K[p]=K[p],K[i]
        a=K[i][i];K[i]=[x/a for x in K[i]]
        for k,r in enumerate(K):
            if k!=i and r[i]:
                z=r[i];K[k]=[x-z*y for x,y in zip(r,K[i])]
    v=tuple(r[-1]for r in K)
    if min(v)>=0:return v

def worst(A,r,c):
    P={tuple(Q(i==j)for i in range(4))for j in range(4)}
    for B in A:
        for i,j in combinations(range(len(B)),2):
            Z=tuple(x-y for x,y in zip(B[i],B[j]))
            t=next((x for x in Z if x),None)
            if t:P.add(tuple(x/t for x in Z))
    if all(len(B)==1 for B in A[1:]):
        U0=tuple(tuple(Q(i==j)for i in range(4))for j in range(4))
        Y=set()
        for U in A[0]:
            C=[tuple(x-y for x,y in zip(U,V))for V in A[0]if V!=U]
            for T in combinations((*U0,*C),3):
                y=point(T)
                if y is not None and all(sum(x*z for x,z in zip(B,y))<=0 for B in C):Y.add(y)
    else:Y={U for J in combinations(sorted(P),3)if (U:=point(J))is not None}
    def ex(v):return exp_bounds(out(I(v)))[1]
    def F(y):return r-12*c+c*sum(ex(min(sum(x*z for x,z in zip(J,y))for J in S))for S in A)
    L=[(F(y),y)for y in Y]
    return max(L),len(Y),len(P)
def certificate(s,r,c,e):
    e=Q(e);A,S=funcs(e)
    (F,y),vertices,planes=worst(A,r,c)
    N=pow_bounds(s,I(e))
    assert F<N[0] and N[1]<2*F
    delta=1-F/N[0]
    # Rounding blocks costs < exp(64); <=(K+1)^4 component types.
    # An additional factor 2 room remains at this fixed sufficient depth.
    K=64
    while K*delta<=65+4*log_bounds(K+1)[1]:K*=2
    t=e/3
    lead=sub(add(I(r-12*c),mul(I(6*c),pow_bounds(2,I(t)))),N)
    assert lead[1]<0
    return dict(s=s,r=r,c=c,e=str(e),atlas_sha256=S,options=[len(a)for a in A],planes=planes,vertices=vertices,
         upper_F=str(F),target_lower=str(N[0]),uniform_slack=str(N[0]-F),
         baseline_leading_difference=[str(q)for q in lead],
         relative_slack=str(delta),sufficient_fixed_macro_depth=K,
         extremizer=[str(x) for x in y])
if __name__=="__main__":
    a=ArgumentParser();a.add_argument("s",nargs="?",type=int);a.add_argument("r",nargs="?",type=int);a.add_argument("c",nargs="?",type=int);a.add_argument("e",nargs="?");p=a.parse_args()
    X=[(p.s,p.r,p.c,p.e)]if p.s else [(30,11874,209,'2.7550745'),(30,11877,210,'2.7551341'),(32,14183,240,'2.7551719')]
    for q in X:print(json.dumps(certificate(*q),sort_keys=True),flush=True)
