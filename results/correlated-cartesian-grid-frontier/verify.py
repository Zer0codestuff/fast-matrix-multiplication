#!/usr/bin/env python3
"""Finite exact multiway contraction checks; asymptotic premises are external."""
from itertools import product, combinations
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
import crossing


def box_controls():
    edges=boxes=axes=full=0
    for shape in [(2,2),(3,3),(2,3,2),(3,3,3),(2,2,2,2),(2,3,2,2)]:
        m=len(shape); q=2**(m-1)
        V=list(product(*(range(g) for g in shape)))
        expected={tuple(sorted((a,b))) for a,b in combinations(V,2) if all(x!=y for x,y in zip(a,b))}
        actual=set()
        for B in product(*(list(combinations(range(g),2)) for g in shape)):
            boxes+=1
            for v in range(q):
                ends=[]
                for s in (0,1):
                    bits=[s]+[s^((v>>j)&1) for j in range(m-1)]
                    ends.append(tuple(B[j][bits[j]] for j in range(m)))
                e=tuple(sorted(ends)); assert e not in actual;actual.add(e);edges+=1
                for j in range(m):
                    w=0 if j==0 else 1<<(j-1)
                    shore=(w&v).bit_count()%2
                    assert ends[shore][j]==B[j][0] and ends[1-shore][j]==B[j][1]; axes+=1
        assert actual==expected and len(actual)==q*prod(comb(g,2) for g in shape)
        full+=len(V)
    return dict(edges=edges,boxes=boxes,axis_incidence=axes,vertices=full)

def prod(x):
    y=1
    for v in x:y*=v
    return y


def controls(m,B,allowed,seed,exhaustive):
    q=1<<(m-1); k=m-1
    banks=[[(i,crossing.basis(i)) for i in range(q)] for _ in range(B)]
    # Assignment indices are separate incidences in every box, even if they
    # are on the same original physical grid vertex.
    if exhaustive:
        assignments=list(product((0,1),repeat=2*q*B))
    else:
        masks=set(range(32))
        masks|={((0x9e3779b9*(j+1))^(0x85ebca6b*j*j))&((1<<(2*q*B))-1) for j in range(64)}
        masks|={sum(((v>>i)&1)*3<<(2*i) for i in range(q*B)) for v in range(16)}
        assignments=[tuple((v>>i)&1 for i in range(2*q*B)) for v in sorted(masks)]
    total=[0]*len(assignments); history=checks=off=0;term_axes={a:0 for a in allowed}; forced=0
    def visit(banks,depth,prefix,tag):
        nonlocal history,checks,off,forced
        if depth==k:
            assert prefix in allowed
            history+=1; term_axes[prefix]+=1
            # Each selected orientation has one two-ended bonded piece
            # per box. Verify its actual local shores on this axis.
            maps=[]
            for i,bank in enumerate(banks):
                assert len(bank)==1
                _,(le,L,re,R,r)=bank[0]
                assert set(le)=={2*v+((prefix&v).bit_count()%2) for v in range(q)}
                assert set(re)==set(range(2*q))-set(le)
                maps.append((i*2*q,le,L,re,R))
            for h,a in enumerate(assignments):
                value=1
                for o,le,L,re,R in maps:
                    p=L[tuple(a[o+j] for j in le)]; z=R[tuple(a[o+j] for j in re)]
                    value*=sum(x*y for x,y in zip(p,z))
                    if not value:break
                good=all(a[j]==a[j+1] for j in range(0,len(a),2));off+=bool(value and not good)
                total[h]+=value;checks+=1
            return
        bit=1<<depth
        lists=[]; ids=[]
        for bank in banks:
            D=dict(bank)
            ids.append([v for v in sorted(D) if not v&bit])
            for v in ids[-1]:lists.append(crossing.crossing(D[v][-1],D[v^bit][-1]))
        valid=[x for x in (0,1) if any(w&((bit<<1)-1)==(prefix|x*bit) for w in allowed)]
        assert valid
        for i,pieces in enumerate(product(*lists)):
            b=valid[(i+tag+seed+depth)%len(valid)]
            if len(valid)==1:forced+=1
            nextbanks=[];z=0
            for bank,vs in zip(banks,ids):
                D=dict(bank);new=[]
                for v in vs:
                    new.append((v,crossing.merge(D[v],D[v^bit],pieces[z],b)));z+=1
                nextbanks.append(new)
            visit(nextbanks,depth+1,prefix|b*bit,tag+i+1)
    visit(banks,0,0,0)
    assert all(v==int(all(a[i]==a[i+1] for i in range(0,len(a),2))) for a,v in zip(assignments,total))
    return dict(axes=sorted(allowed),boxes=B,dimension=m,assignments=len(assignments),histories=history,coefficient_checks=checks,offsupport_terms=off,forced_branch_choices=forced,used=term_axes,exhaustive=exhaustive)


def geo():
    # Scaled rational simplex coordinates; inner product 1/2 times ordinary.
    def dot(u,v):return sum(x*y for x,y in zip(u,v))/2
    checks=0
    for g in range(2,10):
        X=[[F(int(i==j))-F(1,g) for j in range(g)] for i in range(g)]
        for i,j in product(range(g),repeat=2):
            diff=[x-y for x,y in zip(X[i],X[j])]
            assert dot(diff,diff)==int(i!=j)
            for b in (F(0),F(1,7),F(3,5),F(4,5),F(1)):
                u=[x*b for x in diff]
                assert dot(u,diff)==int(i!=j)*b
                for s in (F(1,100),F(1,4),F(1,2),F(1)):
                    upper=[]
                    for sign,x in ((1,X[i]),(-1,X[j])):
                        # Complete u orthogonally to unit norm; the omitted
                        # orthogonal component has zero pairing with x.
                        sq=1-2*s*sign*dot(u,x)+s*s*dot(x,x)
                        t=1-s*sign*dot(u,x)+s*s*dot(x,x)/2
                        assert sq>=0 and t>=0 and t*t>=sq
                        upper.append(t)
                    assert sum(upper)<=2-s*b*int(i!=j)+s*s/2
                    checks+=1
    return checks


def full():
    counts=tests=ledgers=0
    for g,m in [(2,2),(2,3),(2,4),(2,5),(2,6),(3,2),(3,3),(3,4),(4,2),(4,3),(5,2)]:
        V=list(product(range(g),repeat=m)); hist=[0]*(m+1); cross=[0]*m
        for u,v in combinations(V,2):
            k=sum(x!=y for x,y in zip(u,v));hist[k]+=1
            for j in range(m):cross[j]+=u[j]!=v[j]
        M=comb(g**m,2)
        assert hist[0]==0 and sum(hist)==M and hist[m]==g**m*(g-1)**m//2
        for k in range(1,m+1):assert hist[k]==g**m*comb(m,k)*(g-1)**k//2
        assert all(c==F(M)*(1-F(1,g))/(1-F(1,g**m)) for c in cross)
        counts+=M; tests+=1
    # Compare exact two-cut incidence counts on 3x3 diagonal graph.
    V=list(product(range(3),repeat=2)); hist=[0]*5
    for u,v in combinations(V,2):
        if u[0]==v[0] or u[1]==v[1]:continue
        a=(u[0]==0)!=(v[0]==0);b=(u[1]==0)!=(v[1]==0)
        if a and b:hist[3 if (u[0]==0)==(u[1]==0) else 4]+=1
        elif a:hist[1]+=1
        elif b:hist[2]+=1
        else:hist[0]+=1
    assert hist==[2,4,4,4,4]
    # Uniform recurrence product lower, exact rational check on finite
    # reverse sizes, each next at least square of previous.
    for g in range(2,7):
        for seq in product((2,3,4),repeat=3):
            x=g;p=F(1);mprod=1
            for m in seq:
                p*=1-F(1,x);mprod*=m;x=x**m
            assert x==g**mprod and p>F(1,3)
            ledgers+=1
    return dict(full_edges=counts,grids=tests,two_cut_sign_counts=hist,recurrences=ledgers)


def minkowski():
    vals=[(p,x,y) for p,x,y in product(range(1,6),range(8),range(8)) if x*x+y*y<=2*p*p]
    tests=0
    for (p,x,y),(r,u,v) in product(vals,repeat=2):
        assert (x+u)**2+(y+v)**2<=2*(p+r)**2
        for a,b in [(0,13),(13,0),(5,8),(8,5),(9,9)]:
            if 2*(p+r)**2<a*a+b*b:assert x+u<a or y+v<b
        tests+=1
    return tests




def parity(x):return x.bit_count()%2


def nonlaminar(m,sets,allowed,seed,exhaustive=False):
    """Literal independent equality labels with overlapping active axes.

    At inactive axes entire box is at one group, so even off-diagonal
    coefficients of already expanded pieces are local. At active axes,
    each surviving hub is checked against every surviving original row.
    Pair directions are selected as actual affine separators, not a fixed
    Walsh bit for all boxes. Choice of child is deliberately unrelated to
    finite lengths, which tests exact identity independently of budget proof.
    """
    defs=[]; offset=0;banks=[];U=[]
    for C0 in sets:
        C=sorted(C0);q=1<<(len(C)-1);row={j:(0 if i==0 else 1<<(i-1)) for i,j in enumerate(C)}
        defs.append((set(C),q,row,offset));offset+=2*q
        banks.append({v:crossing.basis(v) for v in range(q)});U.append({0})
    if exhaustive:
        assignments=list(product((0,1),repeat=offset))
    else:
        n=offset//2;masks={0,(1<<offset)-1}
        masks|={sum(((v>>i)&1)*3<<(2*i) for i in range(n)) for v in range(32)}
        masks|={((0x9e3779b9*(j+1))^(0x85ebca6b*j*j))&((1<<offset)-1) for j in range(64)}
        # Almost-diagonal inputs exercise cancellation in each individual box.
        masks|={3<<(2*i) for i in range(n)}
        masks|={1<<i for i in range(offset)}
        for (C,q,r,o) in defs:
            if q>=4:masks|={v<<o for v in range(256)}
        assignments=[tuple((v>>i)&1 for i in range(offset)) for v in sorted(masks)]
    total=[0]*len(assignments);hist=checks=off=merged=affine=inactive=hub_checks=0
    used={j:0 for j in allowed};pairdirs=set()
    def visit(S,banks,U,tag):
        nonlocal hist,checks,off,merged,affine,inactive,hub_checks
        # All previous hubs lie in one correct group on each active axis.
        for bi,(C,q,row,o) in enumerate(defs):
            for j in C&S:
                w=row[j]
                for rep,(le,L,re,R,r) in banks[bi].items():
                    for i in le:assert parity(w&(i//2))^(i%2)==parity(w&rep);hub_checks+=1
                    for i in re:assert parity(w&(i//2))^(i%2)==1^parity(w&rep);hub_checks+=1
        if len(S)==1:
            j=next(iter(S));hist+=1;used[j]+=1;maps=[]
            for bi,(C,q,row,o) in enumerate(defs):
                if j not in C:inactive+=1
                for rep,(le,L,re,R,r) in banks[bi].items():
                    maps.append((o,le,L,re,R))
            for h,a in enumerate(assignments):
                value=1
                for o,le,L,re,R in maps:
                    P=L[tuple(a[o+i] for i in le)];Q=R[tuple(a[o+i] for i in re)]
                    value*=sum(x*y for x,y in zip(P,Q))
                    if not value:break
                good=all(a[i]==a[i+1] for i in range(0,len(a),2));off+=bool(value and not good)
                total[h]+=value;checks+=1
            return
        aa=sorted(S);S0=set(aa[:len(aa)//2]);S1=S-S0
        possible=[];plans=[]
        for bi,(C,q,row,o) in enumerate(defs):
            L=C&S0;R=C&S1;bank=banks[bi]
            if not L or not R:plans.append(None);continue
            choices=[(u,e) for u,e in product(range(q),range(2)) if u not in U[bi] and all(parity(row[j]&u)^e==0 for j in L) and all(parity(row[j]&u)^e==1 for j in R)]
            assert choices;u,e=choices[(tag+bi+seed)%len(choices)];pairdirs.add((bi,u,e));affine+=1
            assert len(bank)%2==0
            todo=set(bank);pairs=[]
            while todo:
                v=min(todo);todo.remove(v);matching=[w for w in todo if w^v^u in U[bi]];assert len(matching)==1
                w=matching[0];todo.remove(w);d=v^w^u
                assert len({parity(row[j]&d) for j in C&S})==1
                shift=parity(row[min(C&S)]&d)
                pairs.append((v,w,e^shift));possible.append(crossing.crossing(bank[v][-1],bank[w][-1]))
            plans.append((u,pairs))
        for hi,word in enumerate(product(*possible)):
            b=(hi+seed+tag)%2;new=[];UU=[];pos=0
            for bi,(bank,plan) in enumerate(zip(banks,plans)):
                if plan is None:new.append(bank);UU.append(U[bi]);continue
                u,pairs=plan;D={}
                for v,w,shift in pairs:
                    D[v]=crossing.merge(bank[v],bank[w],word[pos],b^shift);pos+=1;merged+=1
                new.append(D);UU.append(U[bi]|{v^u for v in U[bi]})
            assert pos==len(word);visit(S1 if b else S0,new,UU,tag+hi+1)
    visit(set(allowed),banks,U,0)
    assert all(v==int(all(a[i]==a[i+1] for i in range(0,len(a),2))) for a,v in zip(assignments,total))
    return dict(blocks=len(sets),axes=m,allowed=sorted(allowed),assignments=len(assignments),histories=hist,coefficient_checks=checks,offsupport_terms=off,affine_splits=affine,distinct_pair_dirs=len(pairdirs),merges=merged,inactive_local_blocks=inactive,hub_checks=hub_checks,terminal_axes=used,exhaustive=exhaustive)


def complete_boxes():
    count=0;blocks=edges=0
    for shape in [(2,2),(3,3),(2,3,2),(3,3,3),(2,2,2,2)]:
        V=list(product(*(range(g) for g in shape)));m=len(shape);actual=set()
        for C in (C for k in range(1,m+1) for C in combinations(range(m),k)):
            for B in product(*(list(combinations(range(g),2)) if j in C else [(x,) for x in range(g)] for j,g in enumerate(shape))):
                k=len(C);q=1<<(k-1);blocks+=1
                for v in range(q):
                    endpoints=[]
                    for s in (0,1):
                        bits={j:s^(0 if i==0 else (v>>(i-1))&1) for i,j in enumerate(C)}
                        endpoints.append(tuple(B[j][bits.get(j,0)] for j in range(m)))
                    a,b=endpoints;e=tuple(sorted(endpoints));assert e not in actual;actual.add(e);edges+=1
                    for j in range(m):assert (a[j]!=b[j])==(j in C);count+=1
        assert actual==set(combinations(V,2))
    return dict(blocks=blocks,edges=edges,axis_controls=count)


def balls():
    # Exact concatenation/radial truncation arithmetic. Use rational
    # Pythagorean scales, then test the elementary integer witnesses.
    cases=0
    for r in range(1,8):
        for a,b in product(range(r+1),repeat=2):
            if a*a+b*b>r*r:continue
            for x,y,u,v in product(range(a+1),range(a+1),range(b+1),range(b+1)):
                if x*x+y*y>a*a or u*u+v*v>b*b:continue
                assert x*x+y*y+u*u+v*v<=r*r;cases+=1
    return cases


if __name__=='__main__':
    print(json.dumps(dict(boxes=box_controls(),complete_boxes=complete_boxes(),literal=[controls(2,2,{0,1},2,True),controls(2,3,{1},0,True),controls(3,1,{0,1,2},1,True),controls(3,2,{1,2},3,False)],nonlaminar=[nonlaminar(3,[{0,1},{1,2},{0,2}],{0,1,2},0,True),nonlaminar(3,[{0,1},{1,2},{0,2},{0,1,2},{2}],{0,1,2},1),nonlaminar(4,[{0,1,3},{1,2,3},{0,2},{0},{3}],{0,2,3},3)],geometry=geo(),full=full(),minkowski=minkowski(),balls=balls()),sort_keys=True,indent=2))
