#!/usr/bin/env python3
'''Explore/certify all six-visible cases of the four-release outer pencil, with residual-native GL quotient.''' 
import argparse
from itertools import product,combinations,combinations_with_replacement
from collections import Counter
from residual_release4_five_outer_substitution import prepare,D,ab,add,span,factor,rank,system,solve,mul,compatible
import json,sys

def transpose(M):return tuple(sum((v>>j&1)<<i for i,v in enumerate(M)) for j in range(11))
def basis(W):return tuple(v for v,_ in system(W).values())
def tensor_basis(M):return tuple(sorted({tuple(sorted(v)) for v in factor(M)}))
def relative_vectors(prev):
    # Block-diagonal GL on native 8-space fixing all previously encountered native parts, and identity outside.
    X=span(basis([v&255 for v in prev]));occ=set(X)
    W=X+[next(i for i in range(256) if i not in occ)] if len(X)<256 else X
    return tuple((q<<8)|x for q in range(8) for x in W)
def rank1_splits(M,U,V):
    ((a,b),),=tensor_basis(M)
    out=set()
    for w in relative_vectors(V):
        if w and w!=b:out.add(tuple(sorted(((a,w),(a,w^b)))))
    for w in relative_vectors(U):
        if w and w!=a:out.add(tuple(sorted(((w,b),(w^a,b)))))
    return sorted(out)
def partial_frame(M,n,s,UA,VB):
    r=rank(M);assert r<=s<=n and s-r<=1
    U0=basis(M)
    if s==r:subspaces=[tuple(sorted(span(U0)[1:]))]
    else:
        known=set(span(U0));subspaces=sorted({tuple(sorted(span(U0+(v,))[1:])) for v in relative_vectors(UA) if v not in known})
    for space in subspaces:
        for A in combinations_with_replacement(space,n):
            X=system(A)
            if len(X)!=s:continue
            W=[solve(X,v) for v in M]
            B0=[sum((x>>j&1)<<i for i,x in enumerate(W)) for j in range(n)]
            if n==s:
                if all(B0):yield tuple(zip(A,B0))
                continue
            K=basis([k for k in range(1,1<<n) if mul(A,k)==0]);assert len(K)==n-s
            def extend(j,V,C):
                if j==len(K):
                    if all(C):yield tuple(zip(A,C))
                    return
                k=K[j]
                for v in relative_vectors(V):
                    B=[b^(v if k>>i&1 else 0) for i,b in enumerate(C)]
                    yield from extend(j+1,V+(v,),B)
            yield from extend(0,VB,B0)

def gap1(M,n,A,B):
    r=rank(M)
    if r>n:return
    if r==n:yield from tensor_basis(M);return
    assert r==n-1
    if r==1:yield from rank1_splits(M,A,B);return
    yield from partial_frame(M,n,r,A,B)
    for T in partial_frame(transpose(M),n,r,B,A):yield tuple((b,a) for a,b in T)

def check(A,T,policies):
    # Recursively assign an AB kill or a skip to each of the six new dyads.
    def run(j,AA,BB,used,n0,n1):
        if used==4:return (n0,n1,AA,BB)
        if j==len(T) or used+len(T)-j<4:return
        a,b=T[j]
        if compatible(AA+[a]) is not None:
            r=run(j+1,AA+[a],BB,used+1,n0|(1<<j),n1)
            if r:return r
        if compatible(BB+[b]) is not None:
            r=run(j+1,AA,BB+[b],used+1,n0,n1|(1<<j))
            if r:return r
        return run(j+1,AA,BB,used,n0,n1)
    for P,U in policies:
        R=run(0,U[0],U[1],0,0,0)
        if R:
            n0,n1,AA,BB=R;W=[compatible(AA),compatible(BB),compatible(U[2])]
            f=lambda x,k:(x&255)^mul(W[k],x>>8)
            assert all(not f(t[k],k) for t,k in zip(A,P))
            assert all(not f(T[i][0],0) for i in range(len(T)) if n0>>i&1)
            assert all(not f(T[i][1],1) for i in range(len(T)) if n1>>i&1)
            assert (n0|n1).bit_count()==4
            return (n0,n1,P,W)
def main(n,flag):
    R,I,BB,ds,Q,G=prepare(n);A=sum(G,[])
    UA=tuple(a for a,b,c in A);VB=tuple(b for a,b,c in A)
    Z0=tuple(add(ab(*g[0][:2]),ab(*g[1][:2])) for g in G)
    AX=[span([a for a,b,c in g])[1:] for g in G];BY=[span([b for a,b,c in g])[1:] for g in G]
    assert all(rank([a>>8 for a in v])==2 for v in AX) and all(rank([b>>8 for b in v])==2 for v in BY)
    assert rank(AX[0]+AX[1])==rank(BY[0]+BY[1])==4
    policies=[]
    for J in product(range(3),repeat=4):
        X=[[t[m] for m,t in zip(J,A) if m==i] for i in range(3)]
        if all(compatible(v) is not None for v in X):policies.append((J,X))
    P=sorted(policies,key=lambda t:(sum(x==2 for x in t[0]),sum(abs(len(t[1][i])-2) for i in (0,1))))
    H=[];bad=[];hist=Counter();rhist=Counter();total=0
    def test(T,code):
        nonlocal total
        assert len(T)==6
        v=check(A,T,P)
        hist[code,bool(v)]+=1;total+=1
        if v:
            if hist[code,True]<=3:H.append((code,T,v))
        elif len(bad)<200:bad.append((code,T))
        if total%50000==0:print('checked',total,'bad so far',sum(j for (c,k),j in hist.items() if not k),flush=True)
    if flag=='z2':
        X=add(*Z0)
        for T in tensor_basis(X):
            for x in range(16):
                U=Z0[0]
                for j,(a,b) in enumerate(T):
                    if x>>j&1:U=add(U,ab(a,b))
                r=rank(U);rhist[r]+=1
                if r==2:S=tensor_basis(U)
                elif r==1:S=rank1_splits(U,UA,VB)
                else:continue
                for st in S:test(T+tuple(st),(x.bit_count(),4-x.bit_count(),2,r))
    elif flag in ('z1a','z1b'):
        for m in (0,1):
            p,q=(1,4) if flag=='z1a' else (2,3)
            R0,R1=Z0[m],Z0[1-m]
            if p==1:
                raw={s for F in tensor_basis(R0) for s in F}
            else:
                raw=set(product(AX[m],(v for v in relative_vectors(VB) if v)))|set(product((v for v in relative_vectors(UA) if v),BY[m]))
            for S in sorted(raw):
                a,b=S;M0=add(R0,ab(a,b));M1=add(R1,ab(a,b));r0,r1=rank(M0),rank(M1)
                assert r0<=p and r1<=q and r0>=p-1 and r1>=q-1
                U=UA+(a,);V=VB+(b,)
                for a0 in gap1(M0,p,U,V):
                    U2=U+tuple(a for a,b in a0);V2=V+tuple(b for a,b in a0)
                    for a1 in gap1(M1,q,U2,V2):test(tuple(a0)+tuple(a1)+(S,),(m,p,q,1,r0,r1))
    elif flag=='z0a':
        for m in (0,1):
            for T in tensor_basis(Z0[m]):
                for F in partial_frame(Z0[1-m],4,3,UA,VB):test(T+tuple(F),(m,2,4,0))
    elif flag=='z0b':
        for swap in (0,1):
            X=[transpose(M) for M in Z0] if swap else Z0
            U,V=(VB,UA) if swap else (UA,VB)
            for T in partial_frame(X[0],3,2,U,V):
                VA=V+tuple(b for a,b in T)
                for F in partial_frame(X[1],3,2,U,VA):
                    W=tuple((b,a) for a,b in T+tuple(F)) if swap else T+tuple(F)
                    test(W,(3,3,0,swap))
    else:raise ValueError(flag)
    print('six outer-visible',flag,'hist',sorted(hist.items()),'rank counts',sorted(rhist.items()),'tested',total,'unclosed',sum(j for (c,k),j in hist.items() if not k),flush=True)
    (D/(n+'_release4_six_outer_substitution_'+flag+'.json')).write_text(json.dumps({'released':I,'hist':list(hist.items()),'rank_counts':list(rhist.items()),'proof_samples':H,'unclosed':bad},separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1],sys.argv[2])
