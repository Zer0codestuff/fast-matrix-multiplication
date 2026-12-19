#!/usr/bin/env python3
"""Finite-field, truncated-power-series replay of the mixed-aspect formal slice."""
from itertools import product
from random import Random
import json


def zero(m,n):return [[0]*n for _ in range(m)]
def mm(A,B,p):
    return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*B)]for row in A]
def mlin(A,B,C,p):return [[(x-y+z)%p for x,y,z in zip(a,b,c)]for a,b,c in zip(A,B,C)]
def family(S):
    U=[(j,h,s)for j,(u,v,w)in enumerate(S)for h,s in product(range(u),range(v))]
    V=[(j,h,t)for j,(u,v,w)in enumerate(S)for h,t in product(range(u),range(w))]
    F=[(j,t,s)for j,(u,v,w)in enumerate(S)for t,s in product(range(w),range(v))]
    ui={e:i for i,e in enumerate(U)};vi={e:i for i,e in enumerate(V)}
    W=[zero(len(V),len(U))for _ in F]
    for a,(j,t,s)in enumerate(F):
        for h in range(S[j][0]):W[a][vi[j,h,t]][ui[j,h,s]]=1
    return U,V,F,ui,vi,W


def maps(S,F,p):
    # Same small complement for every multiplicity row/column pair (h,g):
    # this is precisely the B-bimodule invariance.
    out={}
    for i,(ui,vi,wi) in enumerate(S):
        for j,(uj,vj,wj) in enumerate(S):
            cols=[(0,s,z)for s,z in product(range(vi),range(vj))]
            cols += [(1,t,l)for t,l in product(range(wi),range(wj))]
            rows=[(idx,t,s)for idx in range(len(F))for t,s in product(range(wi),range(vj))]
            piv=[]
            for h,(side,rr,cc) in enumerate(cols):
                word=[]
                for idx,t,s in rows:
                    k,l,z=F[idx]
                    value=int((k,l,z)==(j,cc,s) and t==rr) if side else -int((k,l,z)==(i,t,rr) and s==cc)
                    word.append(value%p)
                pre=[int(h==g)for g in range(len(cols))]
                for at,b,c in piv:
                    f=word[at]
                    if f:
                        word=[(x-f*y)%p for x,y in zip(word,b)]
                        pre=[(x-f*y)%p for x,y in zip(pre,c)]
                at=next((x for x,v in enumerate(word)if v),None)
                if at is None:continue
                inv=pow(word[at],-1,p)
                # Nonpivot basis vectors span L1 after full-row elimination.
                piv.append((at,[x*inv%p for x in word],[x*inv%p for x in pre]))
                piv.sort(key=lambda t:t[0])
            out[i,j]=(cols,rows,piv)
    return out


def split(Z,S,ui,vi,M,p):
    P=zero(len(ui),len(ui));Q=zero(len(vi),len(vi))
    for (i,j),(cols,rows,piv)in M.items():
        for h,g in product(range(S[i][0]),range(S[j][0])):
            word=[Z[a][vi[i,h,t]][ui[j,g,s]]for a,t,s in rows]
            pre=[0]*len(cols)
            for at,v,c in piv:
                f=word[at]
                if f:
                    word=[(x-f*y)%p for x,y in zip(word,v)]
                    pre=[(x+f*y)%p for x,y in zip(pre,c)]
            for (side,r,s),x in zip(cols,pre):
                if side:Q[vi[i,h,r]][vi[j,g,s]]=x
                else:P[ui[i,h,r]][ui[j,g,s]]=x
    return P,Q


def nonzero(M):return any(any(row)for row in M)
def shift(series,r,P,Q,p):
    # M' (1-t^r P)=(1-t^r Q)M, computed coefficient by coefficient.
    out=list(series[:r])
    for n in range(r,len(series)):
        out.append([mlin(z,mm(Q,prev,p),mm(known,P,p),p)
                    for z,prev,known in zip(series[n],series[n-r],out[n-r])])
    return out


def replay(S,p,D,structured,seed):
    rng=Random(seed);U,V,F,ui,vi,W=family(S);R=maps(S,F,p);series=[W]
    for r in range(1,D+1):
        block=[zero(len(V),len(U))for _ in F]
        for Z in block:
            if structured:
                for j,(u,v,w)in enumerate(S):
                    for t,s in product(range(w),range(v)):
                        x=rng.randrange(p)
                        for h in range(u): Z[vi[j,h,t]][ui[j,h,s]]=x
            else:
                for row in Z:
                    for s in range(len(row)): row[s]=rng.randrange(p)
        series.append(block)
    # Obscure the structured family by independent formal gauge changes.
    for r in (1,2):
        P=[[rng.randrange(p) for _ in U]for _ in U]
        Q=[[rng.randrange(p) for _ in V]for _ in V]
        series=shift(series,r,P,Q,p)
    changed=0
    for r in range(1,D+1):
        P,Q=split(series[r],S,ui,vi,R,p)
        changed+=nonzero(P)or nonzero(Q)
        series=shift(series,r,P,Q,p)
    for r in range(1,D+1):
        P,Q=split(series[r],S,ui,vi,R,p)
        assert not nonzero(P)and not nonzero(Q)
    matrices=0
    for j,(u,v,w)in enumerate(S):
        for h,g in product(range(u),repeat=2):
            P=zero(len(U),len(U));Q=zero(len(V),len(V))
            for s in range(v):P[ui[j,h,s]][ui[j,g,s]]=1
            for t in range(w):Q[vi[j,h,t]][vi[j,g,t]]=1
            for Z in series[1:]:
                # delta_E at each multiplicity matrix unit remains inside L1.
                delta=[mlin(zero(len(V),len(U)),mm(z,P,p),mm(Q,z,p),p) for z in Z]
                H,K=split(delta,S,ui,vi,R,p)
                assert not nonzero(H) and not nonzero(K)
                if structured:assert not any(nonzero(z)for z in delta)
                matrices+=len(delta)
    return dict(p=p,degree=D,structured=structured,corrected_orders=changed,
                checked_arrow_commutators=matrices)


def run():
    achieved=[]
    for S in ([(2,1,2),(1,2,1)],[(1,1,2),(2,2,1),(1,1,1)]):
        for p in (2,3,7):
            for structured in (True,False):
                achieved.append(replay(S,p,4,structured,1809+3*p+structured))
    return dict(gauge_families=len(achieved),checks=achieved,
                arrow_commutators=sum(x["checked_arrow_commutators"]for x in achieved))


if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
