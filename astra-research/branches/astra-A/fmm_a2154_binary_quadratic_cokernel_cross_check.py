#!/usr/bin/env python3
'''Independent bit-echolon second-order check in characteristic two.'''
from pathlib import Path
from itertools import product,combinations_with_replacement
from fractions import Fraction as Q
import json
from fmm_a1992_KW_rank153_F2_mod4_audit import inds,rank
from fmm_a2151_open_core_exact_tangents import varidx,flips
from fmm_a2152_open_core_quadratic_flip_obstructions import get_terms

def mod(a):
    z=Q(a);assert z.denominator%2;return z.numerator&1

def reduce(x,E):
    for i in sorted(E,reverse=True):
        if x>>i&1:x^=E[i]
    return x

def main():
    D=json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'));A=json.load(open('FMM-A2152-open-core-quadratic-obstructions-result.json'));R=[]
    for U,Q0 in zip(D,A):
        F=[[[Q(v)for v in x]for x in t]for t in U['terms']];n=U['k'];d=U['dims'];P,I=varidx(F);assert all(mod(F[r][h][i])for r,h,i in P)
        V=[[sum(mod(v)<<j for j,v in enumerate(x))for x in t]for t in F]
        slot=lambda x:(x[0]*d[1]+x[1])*d[2]+x[2]
        E={};L=[]
        for r,h,k in I:
            a,b=(h+1)%3,(h+2)%3;v=0;z=[0]*3;z[h]=k
            for i,j in product(inds(V[r][a]),inds(V[r][b])):z[a]=i;z[b]=j;v|=1<<slot(z)
            L.append(v);w=reduce(v,E)
            if w:E[w.bit_length()-1]=w
        D0={tuple(a):x for *a,x in flips(F,I,P)};W=[D0[tuple(z)]for z in Q0['axes']];D1=[sum(mod(z)<<j for j,z in enumerate(x))for x in W];assert rank(D1)==len(D1) and len(E)+len(D1)==len(I)
        for m in D1:
            z=0
            for j in inds(m):z^=L[j]
            assert z==0
        B=[]
        for x in W:
            Y=get_terms(F,x,I);B.append([[sum(mod(v)<<j for j,v in a.items())for a in y]for y in Y])
        O=[]
        for i,j in combinations_with_replacement(range(len(B)),2):
            v=0
            for h in range(3):
                a,b=(h+1)%3,(h+2)%3
                for r in range(n):
                    L0=[(B[i][r][a],B[j][r][b])]
                    if i!=j:L0.append((B[j][r][a],B[i][r][b]))
                    for X,Y in L0:
                        U0=[0]*3
                        for x,y,z in product(inds(X),inds(Y),inds(V[r][h])):
                            U0[a]=x;U0[b]=y;U0[h]=z;v^=1<<slot(U0)
            z=reduce(v,E)
            if z:O.append([i,j,z])
        assert [(a,b)for a,b,z in O]==[(a,b)for a,b,z in Q0['cokernel']]
        assert rank(z for a,b,z in O)==len(O)
        rec=dict(n=n,var=len(I),jrank=len(E),Qrank2=Q0['jrank'],independent_monomials=[[a,b,hex(z)]for a,b,z in O]);R.append(rec);print(rec,flush=True)
    Path('FMM-A2154-open-core-binary-quadratic-obstruction-result.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
if __name__=='__main__':main()
