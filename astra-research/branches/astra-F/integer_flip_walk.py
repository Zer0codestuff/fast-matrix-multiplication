#!/usr/bin/env python3
"""Bounded exact integer flip walk from the verified rank-50 completion."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd
from pathlib import Path
import heapq,json,random
from verify_fmm_f01_completion import full_tensors


def canon(terms):
    out=[]
    for t in terms:
        a,b,c=(tuple(h) for h in t)
        if not (any(a) and any(b) and any(c)):continue
        av=next(x for x in a if x);bv=next(x for x in b if x)
        if av<0:a=tuple(-x for x in a)
        if bv<0:b=tuple(-x for x in b)
        if (av<0)^(bv<0):c=tuple(-x for x in c)
        out.append((a,b,c))
    return tuple(sorted(out))


def primitive(v):
    g=gcd(*v)*(1 if next(u for u in v if u)>0 else -1)
    return tuple(x//g for x in v),g


def groups(T):
    result=[]
    for m in range(3):
        d=defaultdict(list)
        for i,t in enumerate(T):
            v,g=primitive(t[m]);d[v].append((i,g))
        result.append(d)
    return result


def combine(T,m,I,J,v,ki,kj,lam,transpose):
    x=list(T[I]);y=list(T[J]);assert primitive(x[m])==(v,ki) and primitive(y[m])==(v,kj);x[m]=y[m]=v
    r=(m+1)%3;s=(m+2)%3
    x[r]=tuple(ki*u for u in x[r]);y[r]=tuple(kj*u for u in y[r])
    if transpose:r,s=s,r
    x[r]=tuple(a+lam*b for a,b in zip(x[r],y[r]));y[s]=tuple(b-lam*a for a,b in zip(x[s],y[s]))
    out=list(T);out[I]=x;out[J]=y
    return canon(out)


def pair_words(t,m):
    a,b=t[(m+1)%3],t[(m+2)%3]
    ba=[0,0,0]
    for j,x in enumerate(b):ba[x%3]|=1<<j
    u=v=0
    for i,x in enumerate(a):
        c=x%3
        if c==1:u|=ba[1]<<(16*i);v|=ba[2]<<(16*i)
        if c==2:u|=ba[2]<<(16*i);v|=ba[1]<<(16*i)
    return u,v


def rank3(X):
    P={}
    for a,b in X:
        while a|b:
            h=(a|b).bit_length()-1
            if h not in P:P[h]=(a,b);break
            u,v=P[h]
            # subtract if leading coefficients are equal, add otherwise
            if ((a^u)>>h)&1==0:u,v=v,u
            a,b=(a&~(u|v))|(u&~(a|b))|(b&v),(b&~(u|v))|(v&~(a|b))|(a&u)
    return len(P)


def exact_dependency(T,m):
    P={}
    for i,t in enumerate(T):
        u,v=t[(m+1)%3],t[(m+2)%3]
        a={16*j+k:F(x*y) for j,x in enumerate(u) if x for k,y in enumerate(v) if y}
        d={i:F(1)}
        while a:
            k=max(a);g=a[k]
            if k not in P:
                P[k]=({u:v/g for u,v in a.items()},{u:v/g for u,v in d.items()});break
            U,V=P[k]
            for z,c in U.items():
                b=a.get(z,0)-g*c
                if b:a[z]=b
                else:a.pop(z,None)
            for z,c in V.items():
                b=d.get(z,0)-g*c
                if b:d[z]=b
                else:d.pop(z,None)
        if not a:
            copy=[[[F(v) for v in x] for x in t] for t in T]
            y=copy[i][m];assert d[i]
            for k,c in d.items():
                if k!=i:copy[k][m]=[x-c/d[i]*z for x,z in zip(copy[k][m],y)]
            del copy[i]
            return canon(copy),{str(k):str(v) for k,v in d.items()}


def enc(T):
    return [[[int(x) if x.denominator==1 else str(x) for x in v] for v in t] for t in T]


def factor_d(T):
    return tuple(sorted(tuple(sum((x%2)<<i for i,x in enumerate(v)) for v in t) for t in T if all(any(x%2 for x in v) for v in t)))


def walk(depth=7,width=45,cap=4,mode='general',limit=13000):
    begin=canon(json.loads(Path('at50_integer_factors.json').read_text())['terms']);F2=factor_d(begin)
    initial_scores=tuple(rank3(pair_words(t,m) for t in begin) for m in range(3))
    print('initial pair ranks modulo3',initial_scores,'native terms',len(F2),flush=True)
    todo=[(begin,[])];seen={begin};checked=0;bad3=Counter();record=(sum(bool(x) for t in begin for v in t for x in v),begin,[])
    counts=[];rng=random.Random(27470)
    for l in range(depth):
        nxt=[]
        for T,hist in todo:
            if checked>=limit:break
            d=groups(T)
            for m,dd in enumerate(d):
                for prim,gg in dd.items():
                    for (i,u),(j,v) in combinations(gg,2):
                        for tr in (False,True):
                            for a,b,aa,bb in ((i,j,u,v),(j,i,v,u)):
                                for c in (-2,-1,1,2):
                                    Y=combine(T,m,a,b,prim,aa,bb,c,tr)
                                    if Y in seen:continue
                                    if max(abs(x) for t in Y for vec in t for x in vec)>cap:continue
                                    seen.add(Y)
                                    p=hist+[(m,a,b,c,int(tr))]
                                    if mode=='retained' and factor_d(Y)!=F2:continue
                                    checked+=1
                                    if len(Y)<50:
                                        return {'output':enc(Y),'operations':p,'why':'zero term from flip','checked':checked}
                                    r=tuple(rank3(pair_words(t,i) for t in Y) for i in range(3))
                                    for mm,rr in enumerate(r):
                                        if rr==50:continue
                                        bad3[(mm,rr)]+=1
                                        got=exact_dependency(Y,mm)
                                        if got is not None:
                                            Z,c=got;A,B=full_tensors(Z)
                                            if A!=B:
                                                e,f=full_tensors(Y)
                                                Path('at50_flip_debug.json').write_text(json.dumps({'Y':enc(Y),'Z':enc(Z),'Y_valid':e==f,'relation':c,'ops':p,'mode':mm}));assert A==B
                                            return {'output':enc(Z),'operations':p,'why':'exact dependency '+str(mm),'relation':c,'checked':checked}
                                    nz=sum(bool(x) for t in Y for v in t for x in v)
                                    if nz<record[0]:record=(nz,Y,p)
                                    cgrp=sum(len(q)*(len(q)-1)//2 for d in groups(Y) for q in d.values());base=sum(abs(x) for t in Y for v in t for x in v)
                                    score=nz+0.12*base-4*cgrp+rng.random()*3
                                    nxt.append((score,checked,Y,p))
        if not nxt:break
        todo=[(Y,p) for _,_,Y,p in heapq.nsmallest(width,nxt)]
        counts.append({'depth':l+1,'new_exact_flip_states':len(nxt),'total_checked':checked,'best_nonzeros':record[0]})
        print(counts[-1],flush=True)
        if checked>=limit:break
    A,B=full_tensors(record[1]);assert A==B
    return {'output':enc(record[1]),'operations':record[2],'why':'no product reduction','checked':checked,
            'bounds':{'depth':depth,'width':width,'cap':cap,'mode':mode,'state_limit':limit},'counts':counts,
            'bad_mod3_not_rational':{str(k):v for k,v in bad3.items()},'nonzeros':record[0]}

if __name__=='__main__':
    import sys
    kind=sys.argv[1] if len(sys.argv)>1 else 'general'
    r=walk(mode=kind,limit=8000 if kind=='general' else 5000)
    Path(f'at50_flip_{kind}_result.json').write_text(json.dumps(r,separators=(',',':'))+'\n')
    print({k:v for k,v in r.items() if not isinstance(v,list)},flush=True)
