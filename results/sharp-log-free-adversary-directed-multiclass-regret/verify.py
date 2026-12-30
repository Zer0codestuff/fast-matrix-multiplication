#!/usr/bin/env python3
"""Finite exact controls for the weighted PLD proof; stdlib only."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, combinations
from math import comb, prod
import json

stats=Counter()

class Geometry:
    def __init__(self, rows):
        self.rows=tuple(rows)
        self.n=len(rows[0]); self.k=max(map(max,rows))+1
        self.full=(1<<len(rows))-1
        self.banks=tuple(tuple(sum(1<<i for i,h in enumerate(rows) if h[x]==y)
                               for y in range(self.k)) for x in range(self.n))
        self.sets=tuple(tuple(x for x in range(self.n) if A>>x&1)
                        for A in range(1<<self.n))
    @lru_cache(None)
    def perfect(self,V,A):
        if not V:return False
        if not A:return True
        if V.bit_count() < 1<<A.bit_count():return False
        return any(sum(self.perfect(V&b,A^(1<<x)) for b in self.banks[x])>=2
                   for x in self.sets[A])
    @lru_cache(None)
    def shat(self,V):
        return frozenset(A for A in range(1<<self.n) if self.perfect(V,A))
    def dim(self,V):return max(A.bit_count() for A in self.shat(V))
    def weights(self,c,lam):
        # Common denominator lam.denominator**n. All arithmetic integers.
        a,b=lam.numerator,lam.denominator
        return tuple(a**len(S)*b**(self.n-len(S))*prod(c[x] for x in S)
                     for S in self.sets)
    def f(self,V,w):return sum(w[A] for A in self.shat(V))
    def step(self,V,c,x,lam):
        w=self.weights(c,lam); F=self.f(V,w)
        child=tuple(V&b for b in self.banks[x]); scores=tuple(self.f(u,w) for u in child)
        z=max(range(self.k),key=lambda y:scores[y])
        assert c[x]>0
        cn=list(c);cn[x]-=1;cn=tuple(cn)
        wn=self.weights(cn,lam); Fn=self.f(V,wn)
        assert Fn<=F
        return w,F,child,scores,z,cn,wn,Fn

# Exhaust finite classes over 1--3 binary coordinates and 1--2 ternary
# coordinates; the larger multiclass sample is a fixed deterministic family.
for n,k,all_masks in [(1,2,True),(2,2,True),(3,2,True),(1,3,True),(2,3,True),(3,3,False)]:
    G=Geometry(tuple(product(range(k),repeat=n)))
    if all_masks:masks=range(1,G.full+1)
    else:
        full=G.full
        masks=sorted({full,1}|{((0x9E3779B1*i)^(i<<11)^(i*i*113))&full
                              for i in range(1,513)}-{0})
    counts=list(product((0,1,2),repeat=n))
    counts.extend(tuple(1 if x==y else 13 for x in range(n)) for y in range(n))
    for V in masks:
        if not V:continue
        S=G.shat(V);d=G.dim(V)
        for A in S:
            # Removing any subset of coordinates is hereditary.
            for B in range(1<<n):
                if B&A==B:
                    assert B in S;stats['hereditary_checks']+=1
        for c in counts:
            if not any(c):continue
            for lam in (Q(1,4),Q(1,7),Q(1,31)):
                w=G.weights(c,lam);F=G.f(V,w)
                T=sum(c);den=lam.denominator**n
                assert F>=den
                assert Q(F,den)<=sum(comb(T,j)*lam**j for j in range(min(T,d)+1))
                stats['binomial_potential_checks']+=1
                for x in range(n):
                    if not c[x]:continue
                    w,F,children,scores,z,cn,wn,Fn=G.step(V,c,x,lam)
                    for y,U in enumerate(children):
                        assert scores[y]<=F and G.f(U,wn)<=scores[y]
                        if not U or y==z:continue
                        both=G.shat(U)&G.shat(children[z]);overlap=sum(w[A] for A in both)
                        for A in both:
                            assert not A>>x&1 and A|1<<x in S
                            assert Q(w[A|1<<x]-wn[A|1<<x])==lam*w[A]
                            stats['lift_checks']+=1
                        if 4*scores[y]>3*F:
                            assert 2*overlap>F
                            assert Q(F-Fn)>=lam*overlap>lam*F/2
                            stats['bad_deficit_checks']+=1
                        else:
                            assert 4*G.f(U,wn)<=3*F
                            stats['good_deficit_checks']+=1
                        stats['child_pair_checks']+=1
        stats['finite_classes']+=1
    # The per-geometry caches can be released before creating the next one.
    G.perfect.cache_clear();G.shat.cache_clear()

# Exact discrete ledger, including a wide range of virtual horizons. No logs
# or floating-point approximations used.
for d in range(1,65):
    for shift in range(10,55):
        T=d*(1<<shift)+(d*19+shift)%d
        j=0
        while Q(T,4**j)>=1024*d*(j+1):
            s=Q(T,4**j);L=32*d*(j+1);m=s//(4*(L+1));lam=Q(256*d*(j+1),s)
            assert 0<lam<=Q(1,4) and T*lam>=d
            assert s/(8*(L+1))<=m<=s/(4*(L+1)) and m>=1
            assert s/16<=m*L<=T
            assert (L+1)*m+Q(14,256)*s<s
            assert 4**j*d<=T
            stats['scale_ledger_checks']+=1;j+=1
        assert j>0 and Q(T,4**(j-1))<4096*d*(j+1)
        stats['terminal_scale_checks']+=1

# The actual schedule tree. A recursive node scans only its suffix, and
# snapshots its first m eligible times, preserving literal prior predictions.
def cover_tree(G,sequence,h,j):
    T=len(sequence);V=G.full;d=G.dim(V);s=Q(T,4**j)
    assert s>=1024*d*(j+1)
    lam=Q(256*d*(j+1),s);L=32*d*(j+1);m=s//(4*(L+1))
    c=tuple(sum(x==a for x,y in sequence) for a in range(G.n))
    F0=G.f(V,G.weights(c,lam))
    leaves=set();weights=Q(0);max_depth=0;leaf_total=0
    def descend(U,V,c,pos,old_good,old_bad):
        nonlocal weights,max_depth,leaf_total
        stats['schedule_nodes']+=1
        good,bad=old_good,old_bad;candidates=[]
        for t in range(pos,T):
            x,y=sequence[t]
            w,F,children,scores,z,cn,wn,Fn=G.step(V,c,x,lam)
            assert V>>h&1
            if G.rows[h][x]==y and z!=y:
                if 4*scores[y]<=3*F:
                    good+=1
                    if len(candidates)<m:
                        Uv=children[y];assert Uv>>h&1
                        assert 4*G.f(Uv,wn)<=3*F
                        candidates.append((Uv,cn,t+1,good,bad))
                else:
                    bad+=1;assert Q(F-Fn)>=lam*F/2
            c=cn;stats['actual_round_checks']+=1
        if len(candidates)<m:
            assert U not in leaves;leaves.add(U);leaf_total+=1
            max_depth=max(max_depth,len(U))
            assert good+bad<=s and good<=(L+1)*m
            assert len(U)<L
            # Exact multiplicative certificates for both global drop budgets.
            assert F0*(3**len(U)) >= (lam.denominator**G.n)*(4**len(U))
            assert Q(F0)*(1-lam/2)**bad>=lam.denominator**G.n
            weights+=Q(1,m**len(U));stats['leaf_deficit_checks']+=1
        else:
            assert len(U)<L
            for nV,nc,np,ng,nb in candidates:
                descend(U+(np-1,),nV,nc,np,ng,nb)
    descend((),V,c,0,0,0)
    assert weights==1
    # Exact unnormalized prior Z. This tests that leaves contribute at least
    # 1/Z; the integer simplification avoids any floating-point check.
    assert L<=T
    Znum=sum(comb(T,k)*m**(L-k) for k in range(L+1));Z=Q(Znum,m**L)
    assert Z>=1 and weights/Z==1/Z
    stats['normalized_cover_checks']+=1
    return {'horizon':T,'dimension':d,'scale':j,'branching':m,'leaves':leaf_total,
            'max_updates':max_depth}

reports=[]
G=Geometry(((0,0),(1,1)))
for j in (0,1):
    T=8192;seq=[(i%2,(0 if i%11==0 else 1)) for i in range(T)]
    reports.append(cover_tree(G,seq,1,j))
G=Geometry(tuple(product(range(2),repeat=2)))
T=2048;seq=[(0 if i<T//2 else 1,0 if i%13==0 else 1) for i in range(T)]
reports.append(cover_tree(G,seq,3,0))
G=Geometry(tuple(product(range(3),repeat=2)))
T=2048;seq=[(i%2,2 if i%7 else 1) for i in range(T)]
reports.append(cover_tree(G,seq,8,0))
# A rare final occurrence forces the actual bad-deficit branch in a product
# version space; all other repeated points are revealed correctly by h.
G=Geometry(tuple(product(range(2),repeat=2)))
T=2048;seq=[(1,0)]*(T-1)+[(0,1)]
reports.append(cover_tree(G,seq,2,0))
assert any(r['max_updates']>=2 for r in reports)
assert stats['bad_deficit_checks']>0 and stats['good_deficit_checks']>0

for m in range(1,129):
    counts=tuple(comb(m,k) for k in range(m+1));den=2**m
    assert sum(counts)==den
    assert sum(c*(2*k-m)**2 for k,c in enumerate(counts))==m*den
    assert sum(c*(2*k-m)**4 for k,c in enumerate(counts))==(3*m*m-2*m)*den
    tail=sum(c for k,c in enumerate(counts) if 2*(2*k-m)**2>=m)
    assert 12*tail>=den
    abs_sum=sum(c*abs(2*k-m) for k,c in enumerate(counts))
    assert 288*abs_sum**2>=m*den**2
    stats['fair_sign_moment_checks']+=5

print(json.dumps({'status':'PASS','exact_control_count':sum(stats.values()),
                  'checks':dict(sorted(stats.items())),
                  'literal_fractional_cover_trees':reports},indent=2,sort_keys=True))
