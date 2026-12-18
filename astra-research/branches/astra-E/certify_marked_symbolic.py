"""Symbolic proof of two marked-orbit pair kernels after A2+E12+C17+E16."""
from collections import defaultdict,Counter
from functools import lru_cache as memo
from itertools import product
from math import prod
import json,sys
from pathlib import Path
from time import perf_counter
from sympy import sympify,Poly,QQ,symbols
import numpy as np
import five_cut_symbolic as z
from five_cut_symbolic import K,m,zero,one,co,init,cuts,decode,eval_at,row_options
from five_cut_symbolic_relations import as_tuple,evaluate,interpolate
from six_cut_partial_symbolic import PartialCut
HERE=Path(__file__).resolve().parent
M0=7


def fall(a,q):return prod(a-i for i in range(q))


def full_key(T):
    z,U,r=T
    def repr(V):
        d={};return tuple('X' if t<0 else 'L' if t==5 else 'f'+str(t) if t<5 else 'v'+str(d.setdefault(t,len(d))) for t in V)
    t0=min(repr(U[i:]+U[:i]) for i in range(3)) if z=='triangle_cube' else repr(U)
    return decode((z,t0,(r,)))


def get_term(T):
    z,V,r=as_tuple(T)
    def rep(t):return 5 if t=='L' else -1 if t=='X' else 6 if t=='f5' else int(t[1]) if t[0]=='f' else 7+int(t[1])
    return z,tuple(map(rep,V)),r[0]


def apply_setup():
    init(5);A=json.load(open(HERE/'six-cut-partial-scout-d9.json'));P=PartialCut(A['results'][4],A['d']);cuts.append(P)
    O=json.load(open(HERE/'five-cut-symbolic-relations.json'));F={}
    for r in O:
        if 'relation' in r:
            j=r['factor'];F[j]=(as_tuple(r['pivot']),{as_tuple(k):K.from_expr(sympify(v)) for k,v in r['relation']})
    return F


def coords(j):
    f=[q for q in row_options(j,5) if not (j==2 and q==(0,2))]
    return f+list(product(range(2),range(6,7+M0)))


@memo(None)
def canon(I):
    d={};return tuple((a,v if v<7 else d.setdefault(v,7+len(d))) for a,v in I)


def pop(v):return (1<<(v-7)) if v>=7 else 0


@memo(None)
def coefficient(j,T,U,V):
    q=co(6,j,T,U,V);P,C=F[j];a=C.get(full_key(T))
    if a:q-=a*co(6,j,P,U,V)
    return q


def factor(j,T):
    out=[];q=zero.denom
    for u,v in product(coords(j),coords((j+1)%3)):
        f=coefficient(j,T,u,v)
        if f:out.append((u,v,f,pop(u[1])|pop(v[1])));q=q.lcm(f.denom)
    return [(u,v,p.numer*q.exquo(p.denom),k) for u,v,p,k in out],q


def orbcol(T):
    U,dn=factor(2,T);V,dm=factor(0,T);d=dn*dm;rows={};tagmask=0
    for a in T[1]:tagmask|=pop(a)
    a=tagmask.bit_count();sigma=3 if a==3 and T[0]=='triangle_cube' else 1
    for u,v,f,k in U:
        for w,x,g,l in V:
            o=canon((u,v,w,x));q=((k|l)&~tagmask).bit_count();key=(o,q);p=f*g
            if key in rows:rows[key]+=p
            else:rows[key]=p
    out=defaultdict(lambda:zero)
    for (o,q),v in rows.items():
        if v:
            b=len({t for _,t in o if t>=7});e=a+q-b
            assert e>=0
            # Regularized orbit multiplicity (m−1)_(a+q)/(m−1)_b.
            out[o]+=fall(m-1-b,e)*K((v,d))/(sigma*fall(M0-a,q))
    return {k:v for k,v in out.items() if v}


def independent(data,N):
    P=10000019
    def ev(c):
        v=eval_at(c,21);return int(v.numerator)*pow(int(v.denominator),-1,P)%P
    raw=sorted(data,key=lambda d:len(d));A=np.zeros((len(raw),N),dtype=np.int64)
    for i,rec in enumerate(raw):
        for j,c in rec.items():
            if j<N:A[i,j]=ev(c)
    order=np.arange(len(raw));k=0
    for j in range(N):
        nz=np.flatnonzero(A[k:,j]);assert len(nz),('singular section',j);u=k+int(nz[0]);A[[k,u]]=A[[u,k]];order[[k,u]]=order[[u,k]]
        A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,P)%P;nz=np.flatnonzero(A[k+1:,j])+k+1
        A[nz,j:]=(A[nz,j:]-A[nz,j,None]*A[k,j:])%P;k+=1
    return [raw[i] for i in order[:N]]


def solve(tags,pivot):
    support=[x for x in tags if x!=pivot];N=len(support);R=defaultdict(dict);t0=perf_counter()
    for i,t in enumerate(support+[pivot]):
        for row,v in orbcol(t).items():R[row][i]=v if i<N else -v
        if (i+1)%10==0:print('columns',i+1,'rows',len(R),'secs',round(perf_counter()-t0,1),flush=True)
    chosen=independent(list(R.values()),N);data=[]
    for M in range(7,29):
        try:B=evaluate(chosen,N,M)
        except ZeroDivisionError:continue
        data.append((M,B))
        if len(data)<7:continue
        Q=interpolate(data)
        if Q is None:continue
        C=Q+[one]
        if any(sum((v*C[k]*(-1 if k==N else 1) for k,v in row.items()),zero) for row in R.values()):continue
        print('exact row residual',len(R),'samples',len(data),'support',N+1,flush=True)
        return dict(zip(support+[pivot],C)),len(R)
    raise ArithmeticError('no rational symbolic certificate')


def run():
    global F
    F=apply_setup();# quotient identities only modify tensor factor 1
    j=next(q for q in json.load(open(HERE/'marked-orbit-pair-kernel-d27-10000019.json')) if q['factor']==1);R=[];a=symbols('m')
    candidates=[c for c in j['candidates'] if as_tuple(c['pivot']) in (('boundary',('f5',),(8,)),('boundary',('f5',),(11,)))];assert len(candidates)==2
    for c in candidates:
        raw=as_tuple(c['pivot']);K0=get_term(raw);T=[get_term(k) for k,_,_,_ in c['tags']]
        A,N=solve(T,K0);assert A[K0]==one
        # All tags of these marked relations contain the marker, and neither
        # relation contains either pivot name at another ordinary vertex.
        assert all(6 in t[1] for t in A)
        assert not any(t in A and A[t] for t in [('boundary',(6,),x) for x in (8,11) if x!=K0[2]])
        D={Poly(q.denom.as_expr(),a,domain=QQ).monic() for q in A.values()};assert not any(k.q==1 and k>=7 for p in D for k in p.ground_roots())
        q=dict(pivot=K0,exact_rows=N,relation=[[t,str(v)] for t,v in A.items()],poles=[],denominators=sorted(str(p.as_expr()) for p in D))
        R.append(q);(HERE/'marked-symbolic-relations.json').write_text(json.dumps(R,indent=2));print(q['pivot'],q['exact_rows'],q['denominators'],flush=True)

if __name__=='__main__':run()
