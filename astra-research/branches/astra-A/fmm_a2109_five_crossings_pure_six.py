#!/usr/bin/env python3
'''Complete pure residual case with m<=5 (F2), via one-dimensional extension.'''
from pathlib import Path
from itertools import product
from collections import Counter, defaultdict
import json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2103_quad_crossing_native_circuits import bx
from fmm_a2104_quad_five_singleton_exact import rank,coord,dyad


def basis(L):
    p={}
    for x in L:
        while x:
            h=x.bit_length()-1
            if h in p:x^=p[h]
            else:p[h]=x;break
    return p


def mod(x,p):
    for j in sorted(p,reverse=True):
        if x>>j&1:x^=p[j]
    return x


def trym5(F):
    dxyz=[coord(L)[1]for L in F]; h=dxyz.index(max(dxyz));a,b=(h+1)%3,(h+2)%3
    A,n=coord(F[a]);B,m=coord(F[b]);C,k=coord(F[h]);assert k==4
    H=[0]*k
    for a0,b0,c0 in zip(A,B,C):
        x=dyad(a0,b0,m)
        for i in range(k):
            if c0>>i&1:H[i]^=x
    P=basis(H);assert len(P)==k
    L=defaultdict(list)
    for a0,b0 in product(range(1,1<<n),range(1,1<<m)):
        u=dyad(a0,b0,m);L[mod(u,P)].append(u)
    zero=L.pop(0,[]);r=rank(zero)
    if r==4:return ('rank4',H,zero)
    for x,z in L.items():
        if len(z)+r<5:continue
        rr=rank(zero+z)
        if rr==5:return ('rank5',H,zero+z)
    return None


def main():
    source,F=next(load());J=json.load(open('FMM-A2105-quad-crossing-large-overcovers.json'));C=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));assert source==C['source'];B=[]
    for m in range(3):
        L=[]
        for G,Q in zip(C['packets'],C['bases']):
            H={0}
            for j in Q[m][0]:
                x=bx(F[G[j]][m]);H|={v^x for v in H}
            L.append(sorted(H-{0}))
        B.append(L)
    stats=Counter();witness=[];sets={}
    for k,W in J.items():
        for T in W:
            U=[[F for F in product(*(B[m][i]for i in T)) if rank(F)<=4]for m in range(3)]
            sets[str(T)]=[len(S)for S in U]
            for F in product(*U):
                d=tuple(rank(L)for L in F);stats[d]+=1
                res=trym5(F)
                if res:
                    witness.append((T,F,res));print('witness',T,F,res,flush=True)
    print('full stats',stats,'sets',sets,'witnesses',len(witness),flush=True)
    Path('FMM-A2109-fifth-crossing-pure-six-result.json').write_text(json.dumps(dict(source=source,stats=[[k,v]for k,v in sorted(stats.items())],sets=sets,witness=witness))+"\n")

if __name__=='__main__':main()
