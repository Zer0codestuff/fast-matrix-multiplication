#!/usr/bin/env python3
'''Six-crossing support front: colliding physical triple sums then 3-mode joins.'''
from pathlib import Path
from itertools import combinations
from collections import defaultdict, Counter
import time,json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2103_quad_crossing_native_circuits import bx,bitrows


def physical_six(L):
    n=len(L);maps={};R=set();cnt=0
    for i,(p,v) in enumerate(L):
        c=1<<p
        for j in range(i+1,n):
            q,w=L[j]
            if q==p:continue
            d=c|(1<<q);z=v^w
            for k in range(j+1,n):
                r,u=L[k]
                if d>>r&1:continue
                e=d|(1<<r);x=z^u
                if x not in maps:maps[x]=e
                else:
                    o=maps[x]
                    if isinstance(o,list):
                        for b in o:
                            if not b&e:R.add(e|b);cnt+=1
                        o.append(e)
                    else:
                        if not o&e:R.add(e|o);cnt+=1
                        maps[x]=[o,e]
    return R,cnt


def submask(S,n=3):
    Q=S
    while Q:
        if Q.bit_count()>=n:yield Q
        Q=(Q-1)&S


def tolen(U,V,n):
    return (U|sum(1<<j for j in a)for a in combinations(list(bitrows(V&~U)),n-U.bit_count()))


def bind(C,V):
    S=set();T=set();trials=Counter()
    for h in range(3):
        for U in C[h]:
            if U.bit_count()!=6:continue
            K=set(submask(U));trials['six support']+=1
            if all(K & C[k] for k in range(3) if k!=h):S.add(U)
    Q=[[j for j in U if j.bit_count()<6]for U in C]
    for A in Q[0]:
        for B in Q[1]:
            U=A|B
            if U.bit_count()<=6:T.add(U)
    T2=set()
    for U in T:
        if U.bit_count()==6:T2.add(U)
        else:T2.update(tolen(U,V,6))
    for U in T2:
        if U in S:continue
        if any(Q0 in C[2]for Q0 in submask(U)):S.add(U)
    print('six overcovers',len(S),'two-mode seeds',Counter(q.bit_count()for q in T),'two-mode 6sets',len(T2),flush=True)
    return S


def big(roots,V,n):
    R={n:roots}
    for k in range(n,16):
        N=set()
        for U in R[k]:
            for i in bitrows(V & ~U):
                if i < U.bit_length():continue
                W=U|(1<<i)
                if all(W^(1<<j)in R[k]for j in bitrows(W)):N.add(W)
        if not N:break
        R[k+1]=N
        print('full overcovers',k+1,len(N),flush=True)
    return R


def main():
    t0=time.monotonic()
    source,F=next(load());J=json.load(open('FMM-A2105-quad-crossing-native-five-overcovers.json'));E=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));K=json.load(open('FMM-A2110-fifth-crossing-supports-result.json'));assert source==J['source']==E['source']==K['source'];P=E['packets'];X=sum(1<<i for i,G in enumerate(P)if len(G)>1);V=(1<<len(P))-1
    C=[{sum(1<<p for p in T)for T,W in N}for N in J['C']]
    for h in range(3):
        A=[]
        for i,(G,Q) in enumerate(zip(P,E['bases'])):
            H={0}
            for j in Q[h][0]:
                x=bx(F[G[j]][h]);H |= {x^v for v in H}
            A.extend((i,v)for v in sorted(H-{0}))
        U,c=physical_six(A);C[h].update(U);print('axis',h,'nontrivial six relations',len(U),'labeled matches',c,'secs',time.monotonic()-t0,flush=True)
    def mask(I):return sum(1<<i for i in I)
    S6=bind(C,V);G=big(S6,V,6)
    def check(U):
        H=[0,0,0]
        for Q in submask(U):
            for k in range(3):
                if Q in C[k]:H[k]|=Q
        d=H[0]&H[1] | H[0]&H[2] | H[1]&H[2]
        return U&~X&~d==0
    S=[]
    for I,M,H in K['supports']:
        if len(I)<5:S.append(mask(I))
    U5=set(mask(I)for I in combinations(list(bitrows(X)),5));C0=[[set()for i in P]for h in range(3)]
    for h in range(3):
        for U in C[h]:
            if U.bit_count()>=6:continue
            for i in bitrows(U&~X):C0[h][i].add(U)
    T=set()
    for i in bitrows(V&~X):
        for a,b in [(0,1),(0,2),(1,2)]:
            for R in C0[a][i]:
                for Q in C0[b][i]:
                    U=R|Q
                    if U.bit_count()<=5:T.add(U)
    for U in T:
        if U&X:
            if U.bit_count()==5:U5.add(U)
            else:U5.update(tolen(U,V,5))
        elif U.bit_count()==4:U5.update(tolen(U,X,5))
    A0={5:U5};A0.update(G)
    for k,t in A0.items():
        for U in sorted(t):
            if U&X==0 and k<=6:continue
            if check(U):S.append(U)
    print('candidate supports',Counter(x.bit_count()for x in S),'secs',time.monotonic()-t0,flush=True)
    O=dict(source=source,supports=[list(bitrows(U))for U in S],overcovers={k:[list(bitrows(U))for U in sorted(t)]for k,t in G.items()},members=[len(x)for x in C])
    with Path('FMM-A2114-six-crossings-circuits-and-supports-result.json').open('x')as file:json.dump(O,file,separators=(',',':'))

if __name__=='__main__':main()
