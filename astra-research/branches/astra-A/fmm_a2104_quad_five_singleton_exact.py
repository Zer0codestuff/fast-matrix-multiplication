#!/usr/bin/env python3
'''Finish genuinely physical five singleton residual crossings for m ≤4.'''
from pathlib import Path
from itertools import product
from collections import Counter
import json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2103_quad_crossing_native_circuits import bx


def rank(xs):
    P={}
    for x in xs:
        while x:
            h=x.bit_length()-1
            if h in P:x^=P[h]
            else:P[h]=x;break
    return len(P)


def dyad(a,b,d):return sum(b<<(d*i) for i in range(a.bit_length()) if a>>i&1)


def coord(L):
    V=[0];X=[]
    for l in L:
        if l not in V:V += [x^l for x in V]
        X.append(V.index(l))
    return X,(len(V).bit_length()-1)


def opt4(A,B,C):
    # Full span enumerator in minimal ambient Cartesian chart.
    A,n=coord(A);B,m=coord(B);C,k=coord(C)
    H=[0]*k
    for a,b,c in zip(A,B,C):
        x=dyad(a,b,m)
        for i in range(k):
            if c>>i&1:H[i]^=x
    # independent physical pure dyads guarantee H rank k. If two modes
    # are concise 4, every hypothetical rank4 gives four independent
    # dyads forming the entire contraction space in the held mode;
    # actually a single 4D marginal suffices for this exact criterion.
    if max(n,m,k)==4:
        if k!=4:
            witness=opt4(C,A,B) if m==4 else opt4(B,C,A)
            if witness is None:return None
            return [(c,a,b) for a,b,c in witness] if m==4 else [(b,c,a) for a,b,c in witness]
        D={0:0}
        for i,h in enumerate(H):
            assert h not in D
            D.update({a^h:b^(1<<i)for a,b in list(D.items())})
        L=[]
        for a,b in product(range(1,1<<n),range(1,1<<m)):
            x=D.get(dyad(a,b,m),0)
            if x:L.append((a,b,x))
        if rank(z for a,b,z in L)!=4:return None
        S=[]
        for a,b,z in L:
            if rank([o[2]for o in S]+[z])>len(S):S.append((a,b,z))
        e=[]
        for j in range(4):
            for I in product(range(2),repeat=4):
                x=0
                for i,v in enumerate(I):
                    if v:x^=S[i][2]
                if x==1<<j:e.append(I);break
        return [(a,b,sum(e[j][i]<<j for j in range(4)))for i,(a,b,_)in enumerate(S)]
    raise RuntimeError(('low marginal order needs separate exact classifier',n,m,k,A,B,C))


def active_lines(L):
    t=0
    for i,x in enumerate(L):
        if rank(L[:i]+L[i+1:])==rank(L):t|=1<<i
    return t


def main():
    source,F=next(load());J=json.load(open('FMM-A2103-quad-crossing-native-circuits-result.json'));cert=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));assert source==J['source']==cert['source'];B=[]
    for m in range(3):
        L=[]
        for p,(G,Q) in enumerate(zip(cert['packets'],cert['bases'])):
            H={0}
            for j in Q[m][0]:
                x=bx(F[G[j]][m]);H |= {v^x for v in H}
            L.append(sorted(H-{0}))
        B.append(L)
    K={};stats=Counter();winner=[]
    for I in J['sets']:
        U=[]
        for m in range(3):
            H=[]
            for V in product(*(B[m][i]for i in I)):
                r=rank(V)
                if r<=4:H.append((V,active_lines(V),r))
            U.append(H)
        if any(not x for x in U):continue
        for (A,a,n),(B0,b,m),(C,c,k) in product(*U):
            if a&b | a&c | b&c !=31:continue
            stats[n,m,k]+=1
            if max(n,m,k)<4:
                print('LOW',I,n,m,k,A,B0,C,flush=True);continue
            W=opt4(A,B0,C)
            if W:
                print('RECOMPRESSED',I,n,m,k,W,flush=True)
                winner.append((I,A,B0,C,W))
    print('exact',sorted(stats.items()),'witnesses',len(winner),flush=True)
    Path('FMM-A2104-quad-five-singleton-exact-result.json').write_text(json.dumps(dict(stats=[[x,y]for x,y in sorted(stats.items())],winner=winner))+"\n")
if __name__=='__main__':main()
