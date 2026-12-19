#!/usr/bin/env python3
"""Find rank-three subdecompositions not covered by Kruskal uniqueness."""
from audit_integrality import read_sms,transpose,counts,target,bz2,re
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
from math import lcm,gcd
import json,time
D=Path(__file__).resolve().parent
def catalog():
    Q=target();B0=json.loads((D/'rank48_isotopy_certificates.json').read_text())
    for t in B0:
        N=t['variant']
        if not t['standard_brent_verified']:continue
        if N=='Lille reference tensor':
            x=bz2.decompress((D/'lille_4x4x4_tensor.mpl.bz2').read_bytes()).decode().split('Tensor:=TriadSet([',1)[1]
            M=[[F(v) for v in re.findall(r'-?\d+(?:/\d+)?',r)] for r in re.findall(r'Matrix\(4,\s*4,\s*\[\[([\s0-9,\[\]/-]+)\]\]\)',x)[:144]]
            assert len(M)==144 and all(len(a)==16 for a in M);T=[M[i:i+3] for i in range(0,144,3)]
        else:
            L,R,P=[read_sms(D/(N+f'_{k}.sms')) for k in ('L','R','P')];T=[[L[i],R[i],transpose([P[j][i] for j in range(16)])] for i in range(48)]
        if counts(T)!=Q:T=[[a,b,transpose(c)] for a,b,c in T]
        assert counts(T)==Q
        yield N,T
    for i,z in enumerate(json.loads((D/'4x4x4_48_201_public_rank16_ambient_axis_specializations.json').read_text())):
        X=[p[1] for p in z['factor_weights']];T=[[[F(v)*F(q) for v in t[0]],t[1],t[2]] for (q,_),t in zip(z['factor_weights'],X)]
        assert counts(T)==Q
        yield f'astra-axis-{i}',T
def prim(a):
    d=lcm(*(F(x).denominator for x in a));Z=[int(F(x)*d) for x in a];g=gcd(*Z);assert g
    Z=[x//g for x in Z]
    return tuple(-x for x in Z) if next(x for x in Z if x)<0 else tuple(Z)
def triples(W):
    L=set()
    for i,j in combinations(range(len(W)),2):
        a,b=W[i],W[j]
        (p,q,z)=next((p,q,a[p]*b[q]-a[q]*b[p]) for p,q in combinations(range(16),2) if a[p]*b[q]-a[q]*b[p])
        for k in range(j+1,len(W)):
            v=W[k];va=v[p]*b[q]-v[q]*b[p];vb=a[p]*v[q]-a[q]*v[p]
            if all(x*z==y*va+s*vb for x,y,s in zip(v,a,b)):L.add((i,j,k))
    return L
def main():
    out=[];tic=time.monotonic()
    for n,T in catalog():
        U=[[prim(t[m]) for t in T] for m in range(3)]
        for W in U:assert len(set(W))==48
        Q=[triples(W) for W in U];P=set(t for A,B in combinations(Q,2) for t in A&B)
        S=[{'indices':t,'nonfull_modes':[m for m,x in enumerate(Q) if t in x]} for t in sorted(P)]
        print(n,[len(x) for x in Q],'exchange candidates',S,'seconds',round(time.monotonic()-tic,2),flush=True)
        out.append({'name':n,'dependent_triples':[len(x) for x in Q],'potential_exchanges':S})
    (D/'rank48_small_rational_exchange_screen.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
