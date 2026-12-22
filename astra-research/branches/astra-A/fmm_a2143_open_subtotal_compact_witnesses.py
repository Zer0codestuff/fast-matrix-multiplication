#!/usr/bin/env python3
'''Build comparable compact exact tapes for the three presently unclosed subtotals.'''
from pathlib import Path
from itertools import product
import json,collections
from fmm_a2017_KW25_binary_pin_frontier import basis,rem,pin
from fmm_a2018_KW25_binary_full_shell import tensor,compact
from fmm_a1992_KW_rank153_F2_mod4_audit import inds
from fmm_a2027_KW_nonuniform_sections import dyad,nullspace,components
from fmm_a2028_KW_optimal_free_bank import solve


def coord(V):
    P={};b=[]
    for t in V:
        x=t;u=0
        while x:
            j=x.bit_length()-1
            if j in P:
                z,w=P[j];x^=z;u^=w
            else:
                P[j]=x,u^(1<<len(b));b.append(t);break
    def to(v):
        u=0
        for j in sorted(P,reverse=True):
            if v>>j&1:z,w=P[j];v^=z;u^=w
        return u
    return to,len(b)

def soft(T,h,d):
    a,b=(h+1)%3,(h+2)%3;L=nullspace([sum(x[b]<<(d[b]*i)for i in inds(x[a]))for x in T]);C=components(L,T)
    for I,K in C:solve(I,K,T,h,limit=80000)
    return [t for t in T if all(t)]

def build(A,B):
    r,J=pin(A);V=list(range(len(A)));C=[t.copy()for t in B]
    for i,hs in r:
        h=hs[0];V.remove(i);b=basis(A[j][h]for j in V);p=rem(A[i][h],b);assert p;k=p.bit_length()-1
        for v in C:
            if rem(v[h],b)>>k&1:v[h]^=A[i][h]
        C=[v for v in C if all(v)]
    assert V==J
    A0=[A[i]for i in V];assert tensor(A0)==tensor(C)
    W=[coord([a[h]for a in A0])for h in range(3)];d=tuple(x[1]for x in W)
    A1=[[W[h][0](t[h])for h in range(3)]for t in A0];B1=[[W[h][0](t[h])for h in range(3)]for t in C];B1=[v for v in B1 if all(v)];assert tensor(A1)==tensor(B1)
    for _ in range(3):
        n=len(B1)
        for h in range(3):B1=soft(B1,h,d)
        if len(B1)==n:break
    assert tensor(A1)==tensor(B1)
    return A1,B1,d,r

def main():
    P=sorted(Path('.').glob('FMM-A2142-scan0-open-subtotal-*.json'));J=[];M={};R=[]
    for path in P:
        Z=json.load(path.open());A,B=Z['A'],Z['B'];sig=tuple(Z['metadata']['active'])
        C,D,e,r=build(A,B);n=len(C);z=dict(path=path.name,counts=[len(A),len(B),n,len(D)],shape=e,active=sig,pins=r)
        print(z,flush=True)
        if len(D)<n:
            print('CANDIDATE genuine old subtotal shorter',len(D),n,path,flush=True)
        key=tuple(tuple(v)for v in D)
        if sig not in M:
            R.append({**z,'terms':C,'target_rank':n})
            M[sig]=set()
        if key not in M[sig]and len(D)<=n+3:
            R.append({**z,'terms':D,'target_rank':n});M[sig].add(key)
        J.append(z)
    with Path('FMM-A2143-open-subtotal-compact-jobs.json').open('x')as file:json.dump(dict(jobs=R,rows=J),file,separators=(',',':'))
    with Path('FMM-A2143-open-subtotal-compact-jobs.txt').open('x')as file:
        file.write(str(len(R))+'\n')
        for x in R:
            file.write(' '.join(map(str,(len(x['terms']),*x['shape'],x['target_rank'])))+'\n')
            for v in x['terms']:file.write(' '.join(map(str,v))+'\n')
if __name__=='__main__':main()
