"""Recombine native Laurent jets with pair sweeps and exact shared bank rank factorizations."""
import itertools as it,collections as co,json,sys
from fractions import Fraction as Q
from pathlib import Path
import fmm_a1237_portal_native_shears as m
from fmm_a1239_portal_laurent_pole_packets import lseries,addatom,pluck
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1244_portal_double_boundary_search import specs
def jets(E,I):
    R=[]
    for j in I:
        A=E[j]
        ell=[min(L)for L in A]
        assert sum(ell)<=0
        for z in it.product(*(range(v,v-sum(ell)+1)for v in ell)):
            if not sum(z) and all(t in U for U,t in zip(A,z)):
                R.append([F[e].copy()for F,e in zip(A,z)])
    return R
def tensor(S):
    W={}
    for F in S:addatom(W,F)
    return W
def canon(S):
    W={}
    for F in S:
        U=[m.ray(V)for V in F]
        c=Q(1)
        for V,T in zip(F,U):c*=V[T[0][0]]
        W[tuple(U)]=W.get(tuple(U),0)+c
    return [[{k:v*(w if not h else 1)for k,v in V}for h,V in enumerate(F)]for F,w in W.items()if w]
def transpose(A):
    B=co.defaultdict(dict)
    for i,R in A.items():
        for j,c in R.items():B[j][i]=c
    return dict(B)
def matrix_decomp(A):
    """Sparse outer factors via exact full-pivot echelon reduction."""
    Z=[]
    while A:
        I=transpose(A)
        i,j=min(((i,j)for i,R in A.items()for j in R), key=lambda t:(len(A[t[0]])*len(I[t[1]]),int(abs(A[t[0]][t[1]])!=1),t))
        v=A[i][j];B={k:c/v for k,c in A[i].items()};C=I[j]
        Z.append((C,B))
        for k,c in C.items():
            m.add(A[k],B,-c)
            if not A[k]:del A[k]
    return Z
def sweep(S,h,style=0):
    a,b=(h+1)%3,(h+2)%3
    D=co.defaultdict(list)
    for F in S:D[m.ray(F[h])].append(F)
    R=[]
    for H,L in D.items():
        if len(L)==1:R+=L;continue
        X=co.defaultdict(dict)
        for F in L:
            c=F[h][H[0][0]]
            for i,u in F[a].items():m.add(X[i],F[b],c*u)
        X={i:F for i,F in X.items()if F}
        if style:X=transpose(X)
        for U,V in matrix_decomp(X):
            W=[None]*3;W[h]=dict(H);W[a],W[b]=(V,U)if style else (U,V);R.append(W)
    return canon(R)
def pairtrim(S):
    for h in range(3):
        F=m.paired(S,h);piv,ker=dependencies(F,m.P)
        if not ker:continue
        piv,ker=dependencies(F)
        if not ker:continue
        S=[[W.copy()for W in F]for F in S]
        for k in ker:
            j=max(k);assert k[j]==1
            for i,c in k.items():
                if i!=j:m.add(S[i][h],S[j][h],-c)
            S[j][h].clear()
        S=[F for F in S if all(F)]
    return S
def shorten(U):
    S0=canon(U);old=tensor(S0); B=S0
    for order in it.permutations(range(3)):
        for ss in (0,1):
            S=pairtrim(S0)
            for cycle in range(5):
                n=len(S)
                for h in order:S=sweep(S,h,ss)
                S=pairtrim(S)
                if len(S)>=n:break
            if len(S)<len(B):
                assert tensor(S)==old;B=S
    return B
def main():
    H=[]
    for j,(X,c,k) in enumerate(specs()):
        if len(sys.argv)>1 and j not in map(int,sys.argv[1:]):continue
        E=lseries(X,c,emin=-19,emax=11);G=pluck(E);R=[]
        for W in G:
            q=W['indices'];V=shorten(jets(E,q));R+=V
        R+=jets(E,[k for k in range(153)if not sum(map(min,E[k]))]);m.brent(R)
        base=len(R);Z=shorten(R);m.brent(Z)
        M=dict(label=k,case=j,base=base,shortened=len(Z));H.append(M)
        if j%12==11 or len(Z)<=154:print(M,flush=True)
        if len(Z)<=154:
            m.dump_tape(f'A1236/full-cleanup-boundary-{j}-exact-{len(Z)}.json',Z,M)
        if len(Z)<=152:
            raise SystemExit('verified 152 or below')
    with Path('FMM-A1270-portal-double-boundary-full-jet-cleanup.json').open('x')as file:json.dump(H,file);file.write('\n')
if __name__=='__main__':main()
