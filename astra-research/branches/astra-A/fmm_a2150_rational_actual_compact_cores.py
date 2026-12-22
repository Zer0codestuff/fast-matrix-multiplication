#!/usr/bin/env python3
'''Lift the two native compact core tensors to their actual rational coordinates.'''
from pathlib import Path
from itertools import product
import json,math
from fractions import Fraction as Q
from fmm_a2039_KW_rational_conic_reduction import load


def elim(V):
    p={};L=[]
    def reduce(f):
        x={k:Q(v)for k,v in f.items()if v};u={}
        for h in sorted(p,reverse=True):
            c=x.get(h,0)
            if not c:continue
            v,w=p[h]
            for i,y in v.items():
                k=x.get(i,0)-c*y
                if k:x[i]=k
                else:x.pop(i,None)
            for i,y in w.items():
                u[i]=u.get(i,0)+c*y
        return x,u
    for f in V:
        x,u=reduce(f)
        if not x:continue
        h=max(x);c=x[h];n=len(L);L.append(f);w={i:-v/c for i,v in u.items()if v};w[n]=1/c;p[h]=({i:v/c for i,v in x.items()},w)
    return L,reduce


def main():
    src,F=next(load());J=json.load(open('FMM-A2148-global-projection-kernels-jobs.json'));assert src==J['source'];B=[]
    for i,T in enumerate(J['jobs']):
        I=T['active'];A=[F[i]for i in I];L=[elim([t[h]for t in A])for h in range(3)];d=[len(v)for v,R in L];G=[]
        for t in A:
            y=[]
            for h,(D,R) in enumerate(L):
                a,u=R(t[h]);assert not a;y.append([u.get(i,0)for i in range(len(D))])
            G.append(y)
        D0=[];q=True
        for h in range(3):
            pass
        for row in G:
            u=[]
            for v in row:
                x=0
                for i,z in enumerate(v):
                    if Q(z).denominator%2==0:q=False
                    if Q(z).numerator%2:x|=1<<i
                u.append(x)
            D0.append(u)
        C=dict(source=src,active=I,k=len(I),dims=d,all_denominators_odd=q,matching_binary_coordinate_terms=(D0==T['compact']) if q else False,terms=[[[str(z)for z in v]for v in t]for t in G],bases=[[{str(i):str(x)for i,x in f.items()}for f in v]for v,R in L]);B.append(C)
        print({k:v for k,v in C.items()if k not in ('bases','terms')},flush=True)
    Path('FMM-A2150-actual-rational-compact-cores-result.json').write_text(json.dumps(B,separators=(',',':'))+'\n')
if __name__=='__main__':main()
