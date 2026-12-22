#!/usr/bin/env python3
'''Exact exceptional tangent parameters from a polynomial minor of the full Jacobian.'''
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from collections import defaultdict
from math import lcm
from flint import fmpz_mat as IM,fmpq_poly as P,fmpq as Qf
import json,sys
from fmm_a2152_open_core_quadratic_flip_obstructions import elimination
from fmm_a2168_exact_curve_multiway_circuit_census import basis_poly


def poly_columns(W,d):
    out=[]
    for t in W:
        for h in range(3):
            a,b=(h+1)%3,(h+2)%3;v,w=t[a];x,y=t[b];
            for i in range(d[h]):
                C=[{}for _ in range(3)];
                for j,k in product(range(d[a]),range(d[b])):
                    I=[0]*3;I[h]=i;I[a]=j;I[b]=k;p=(I[0]*d[1]+I[1])*d[2]+I[2]
                    for h0,z in enumerate((v[j]*x[k],v[j]*y[k]+w[j]*x[k],w[j]*y[k])):
                        if z:C[h0][p]=z
                out.append(C)
    return out

def evalcol(C,t):
    S=defaultdict(Q)
    for h,v in enumerate(C):
        c=t**h
        for i,k in v.items():S[i]+=c*k
    return {i:x for i,x in S.items()if x}

def find_minor(C,t):
    E={};I0=[];J0=[]
    for i,Y in enumerate(C):
        x=evalcol(Y,t)
        for j in sorted(E,reverse=True):
            a=x.pop(j,0)
            if not a:continue
            for k,v in E[j].items():
                y=x.get(k,0)-a*v
                if y:x[k]=y
                else:x.pop(k,None)
        if x:
            h=max(x);z=x.pop(h);E[h]={i:v/z for i,v in x.items()};I0.append(h);J0.append(i)
    return I0,J0

def det_interpolant(A,d):
    t=P([0,1]);cur=P([1]);out=P([0]);L=[]
    for x in range(d+1):
        T=IM([[a+b*x+c*x*x for a,b,c in row]for row in A]);L.append(int(T.det()));
    for j in range(len(L)):
        out+=cur*L[0];cur=cur*(t-j)/Qf(j+1);L=[b-a for a,b in zip(L,L[1:])]
    for x in [-2,-3,d+1]:
        T=IM([[a+b*x+c*x*x for a,b,c in row]for row in A]);assert out(x)==T.det()
    return out

def main():
    u=int(sys.argv[1])if len(sys.argv)>1 else 17
    if u==17:W,_=basis_poly()
    else:
        R=json.load(open('FMM-A2169-alternate22-component-replay-result.json'));K=json.load(open(R['source']));T=[[[Q(v)for v in x]for x in t]for t in zip(*(K[k]for k in 'uvw'))]
        d=R['d'];D=R['nonflip_short'][0];V=[[[Q(0)]*l for l in d]for t in T]
        for (i,h,j),x in zip(R['variables'],D):V[i][h][j]=Q(x)
        W=[list(zip(t,v))for t,v in zip(T,V)]
    d=[len(v)for v,w in W[0]];C=poly_columns(W,d);constant=[a for a,b,c in C if not b and not c];vary=[p for p in C if p[1]or p[2]];R,r=elimination(constant);V=[[R(x)for x in p]for p in vary];print('width',u,'constant rank',r,'columns varying',len(V),flush=True)
    I,J=find_minor(V,Q(-2));n=len(I);M=[]
    for i in I:
        row=[[p.get(i,0)for p in V[j]]for j in J];a=lcm(*(x.denominator for v in row for x in v));M.append([tuple(int(x*a)for x in v)for v in row]);
    deg=sum(max((k for row in M for k,x in enumerate(row[j])if x),default=0)for j in range(n));print('polynomial minor size',n,'degree ceiling',deg,'generic witnessed rank',r+n,flush=True)
    P0=det_interpolant(M,deg);assert P0 and P0(-2)!=0;fac=P0.factor();root=[];out=[]
    for x,k in fac[1]:
        if x.degree()==1:root.append(Q(str(-x[0]/x[1])))
        out.append([str(x),k])
    R0=[]
    for t in sorted(set(root)):
        j,h=find_minor(V,t);R0.append([str(t),r+len(j)]);print('root',t,'full derivative rank',r+len(j),flush=True)
    print('det factors',out,'ranks',R0,flush=True)
    Path(f'FMM-A2174-core{u}-exceptional-Jacobian-parameters-result.json').write_text(json.dumps(dict(width=u,shape=d,constant_rank=r,minor_size=n,minor_degree=P0.degree(),rank_at_minus2=r+n,factors=out,rational_rank_cases=R0,minor_rows=I,minor_cols=J),indent=2)+'\n')
if __name__=='__main__':main()
