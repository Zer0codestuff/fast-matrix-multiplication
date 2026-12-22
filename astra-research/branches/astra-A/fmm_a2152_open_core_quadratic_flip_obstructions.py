#!/usr/bin/env python3
'''Project second-order coefficients of all exact tangent directions modulo J.'''
from pathlib import Path
from itertools import product,combinations_with_replacement
from fractions import Fraction as Q
from collections import defaultdict,Counter
import json
from fmm_a2151_open_core_exact_tangents import varidx,jac,flips,mat


def clean(x):return {k:Q(v)for k,v in x.items()if v}

def elimination(B):
    E={}
    def reduce(x):
        x=clean(x)
        for h in sorted(E,reverse=True):
            c=x.pop(h,0)
            if not c:continue
            for k,v in E[h].items():
                y=x.get(k,0)-c*v
                if y:x[k]=y
                else:x.pop(k,None)
        return x
    for u in B:
        x=reduce(u)
        if x:
            h=max(x);c=x.pop(h);E[h]={i:v/c for i,v in x.items()}
    return reduce,len(E)

def get_terms(F,V,I):
    R=[[{}for k in range(3)]for t in F]
    for (r,h,j),v in zip(I,V):
        if v:R[r][h][j]=v
    return R

def Q2(F,L,R,d,same):
    O=defaultdict(Q)
    for r,U in enumerate(F):
        if not any(L[r])or not any(R[r]):continue
        for k in range(3):
            a,b=(k+1)%3,(k+2)%3
            H=[(L[r][a],R[r][b])]
            if not same:H.append((R[r][a],L[r][b]))
            for X,Y in H:
                for (i,u),(j,v),(l,w) in product(X.items(),Y.items(),U[k].items()):
                    I=[0]*3;I[a]=i;I[b]=j;I[k]=l;O[(I[0]*d[1]+I[1])*d[2]+I[2]]+=u*v*w
    return clean(O)

def main():
    J=json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'));A=json.load(open('FMM-A2151-open-rational-core-jacobians-result.json'));O=[]
    for G,S in zip(J,A):
        F=[[[Q(v)for v in r]for r in t]for t in G['terms']];n=G['k'];d=G['dims'];P,I=varidx(F);J0,Jcols=jac(F,d,I);D=flips(F,I,P)
        if len(D)!=S['nullity']:
            X=[];dd=[]
            for a,b,h,x in D:
                sx=mat(X+[x],len(I)).rank()
                if sx>len(X):X.append(x);dd.append((a,b,h,x))
            D=dd
        assert len(D)==S['nullity'] and mat([x[-1]for x in D],len(I)).rank()==len(D)
        X=[get_terms(F,x,I)for a,b,h,x in D];Y=[[{j:v for j,v in enumerate(f)if v}for f in t]for t in F]
        red,r=elimination(Jcols);assert r==len(I)-len(D);R=[];Z=[]
        for i,j in combinations_with_replacement(range(len(D)),2):
            q=Q2(Y,X[i],X[j],d,i==j)
            if not q:continue
            u=red(q);Z.append([i,j,len(q),bool(u)])
            if u:R.append([i,j,[[k,str(v)]for k,v in sorted(u.items())]])
        print(n,'quadratic source',len(Z),'cokernel nonzero',[(i,j,D[i][:3],D[j][:3],len(v))for i,j,v in R],flush=True)
        O.append(dict(n=n,d=d,jrank=r,axes=[x[:3]for x in D],quadratic_terms=Z,cokernel=R))
    Path('FMM-A2152-open-core-quadratic-obstructions-result.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
if __name__=='__main__':main()
