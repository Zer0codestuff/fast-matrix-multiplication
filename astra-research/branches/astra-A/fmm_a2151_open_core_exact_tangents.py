#!/usr/bin/env python3
'''Exact gauge-fixed tangent space of the two actual Q local tensors.'''
from pathlib import Path
from itertools import product, combinations
from fractions import Fraction as Q
from collections import defaultdict,Counter
from math import lcm,gcd
from functools import reduce
from flint import fmpz_mat as IM
import json,random


def vect(V,idx):return [V.get(k,0)for k in idx]

def primitive(v):
    g=reduce(gcd,(abs(x)for x in v),0);assert g
    sg=next(x for x in v if x);return [x//(g if sg>0 else -g)for x in v]

def integer(v):
    x=lcm(*(Q(z).denominator for z in v));return [int(x*z)for z in v]

def mat(V,w):return IM([integer(v)for v in V])if V else IM(0,w)

def varidx(F):
    fixed={(r,h,next(j for j,v in enumerate(f[h])if v))for r,f in enumerate(F)for h in (0,1)}
    I=[(r,h,j)for r,f in enumerate(F)for h in range(3)for j in range(len(f[h]))if (r,h,j)not in fixed]
    return fixed,I

def jac(F,d,I):
    cols=[];m=d[1]*d[2]
    for r,h,z in I:
        a,b=(h+1)%3,(h+2)%3;Z={};
        for j,k in product(range(d[a]),range(d[b])):
            y=F[r][a][j]*F[r][b][k]
            if not y:continue
            X=[0]*3;X[h]=z;X[a]=j;X[b]=k;Z[(X[0]*d[1]+X[1])*d[2]+X[2]]=y
        cols.append(Z)
    t=d[0]*m
    return IM([integer([c.get(i,0)for c in cols])for i in range(t)]),cols

def flips(F,I,fixed):
    D=[]
    for h in range(3):
        a,b=(h+1)%3,(h+2)%3
        for i,j in product(range(len(F)),repeat=2):
            if i==j:continue
            x,y=F[i][h],F[j][h];c=next(s for s,z in enumerate(x)if z)
            if not y[c]:continue
            v=y[c]/x[c]
            if [f*v for f in x]!=y:continue
            U=defaultdict(Q)
            for k,t in enumerate(F[j][a]):U[i,a,k]=v*t
            for k,t in enumerate(F[i][b]):U[j,b,k]=-t
            for r,g,k in fixed:
                if r not in (i,j):continue
                if U[r,g,k]:
                    q=U[r,g,k]/F[r][g][k]
                    for l,t in enumerate(F[r][g]):U[r,g,l]-=q*t
                    for l,t in enumerate(F[r][2]):U[r,2,l]+=q*t
            if any(U.values()):D.append((i,j,h,vect(U,I)))
    return D

def select(D,N,I,Flip):
    # Greedy support minimization modulo the known flip span. Add flip
    # directions and exploratory nullspace combinations without changing
    # the tensor derivative; only return actual vectors outside that span.
    G=mat([a for *z,a in D],len(I));fr=G.rank(); C=[]
    for v in N:
        if mat([*[x[-1]for x in D],v],len(I)).rank()>fr:C.append(v)
    weights=sorted((len({x[0]for x,z in zip(I,v)if z}),i)for i,v in enumerate(C))
    return fr,[C[i]for k,i in weights[:14]],weights

def main():
 J=json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'));O=[]
 for G in J:
    F=[[[Q(v)for v in r]for r in t]for t in G['terms']];d=G['dims'];P,I=varidx(F);J0,C=jac(F,d,I);V,k=J0.nullspace();N=[primitive([int(V[j,i])for j in range(len(I))])for i in range(k)]
    D=flips(F,I,P)
    for i,j,h,u in D:
        w=J0*IM([[z]for z in integer(u)]);assert all(not x for x in w.entries())
    assert all(not x for x in (J0*IM(N).transpose()).entries())
    r,A,Y=select(D,N,I,k);print('n',G['k'],'dims',d,'parameters',len(I),'tangents',k,'flip span',r,'nonflip supports',Y[:14],flush=True)
    O.append(dict(n=G['k'],dims=d,var=I,gauge=sorted(P),nullity=k,shared_factor_rank=r,supports=Y,nonflip_short=A))
 Path('FMM-A2151-open-rational-core-jacobians-result.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
if __name__=='__main__':main()
