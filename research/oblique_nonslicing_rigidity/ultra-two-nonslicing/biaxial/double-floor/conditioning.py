"""Replays sharp Laurent witnesses and the block recurrence exactly."""
from fractions import Fraction
from itertools import product
from random import Random
import json
from replay import contexts, times_binomial
from collections import Counter
from itertools import combinations


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def mm(a,b):
    cols = list(zip(*b))
    return [[dot(row,col) for col in cols] for row in a]


def add(a,b,sgn=1):
    return [[x+sgn*y for x,y in zip(u,v)] for u,v in zip(a,b)]


def scale(a,s):
    return [[s*x for x in row] for row in a]


def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]


def recurrence():
    rng = Random(219)
    checks=0
    for h in range(2, 9):
        for d in range(1, h):
            R=h+d
            A=[[rng.randrange(-5,6) for _ in range(d)] for _ in range(h)]
            B=[[rng.randrange(-5,6) for _ in range(h)] for _ in range(d)]
            P=[row+ext for row,ext in zip(eye(h),A)]
            Q=add(eye(h),mm(A,B),-1)+B
            Z=scale(A,-1)+eye(d)
            W=[row+ext for row,ext in zip(scale(B,-1),add(eye(d),mm(B,A),-1))]
            vals=[rng.randrange(1,8) for _ in range(R)]
            # Deliberately group adjacent diagonal coordinates to test block widths >1.
            for i in range(1,R,2):
                vals[i]=vals[i-1]
            diagonal=[[vals[i]*int(i==j) for j in range(R)] for i in range(R)]
            assert mm(P,Q)==eye(h)
            assert mm(Z,W)==add(eye(R),mm(Q,P),-1)
            M=mm(mm(P,diagonal),Q)
            U=mm(mm(P,diagonal),Z)
            for i in range(0,R,2):
                stop=min(i+2,R)
                K=mm([row[i:stop] for row in P],Q[i:stop])
                C=mm(U,mm([row[i:stop] for row in W],Q[i:stop]))
                assert add(scale(K,vals[i]),mm(M,K),-1)==C
                checks+=h*h
                for q in range(1,1+(h-1)//d):
                    # Independent rearrangement: (λ-M)K=C ⇒ telescoping powers.
                    LHS=scale(K,vals[i]**q)
                    tail=K
                    for _ in range(q):
                        tail=mm(M,tail)
                    RHS=tail
                    part=C
                    for j in range(q):
                        RHS=add(RHS,scale(part,vals[i]**(q-1-j)))
                        part=mm(M,part)
                    assert LHS==RHS
                    checks+=h*h
    return checks


def certificate(D,L,n,mod):
    classes=L-D
    sizes=[D//classes+int(j<D%classes) for j in range(classes)]
    assert sum(sizes)+len(sizes)==L
    usable=n-1
    equations=0
    pole=0
    first_nonzero=False
    for u in sizes:
        if u==1:
            # One tile, two disjoint coordinate slabs; both require no poles.
            equations+=n
            continue
        slots=[[] for _ in range(n)]
        j=0
        for a in range(1,u+2):
            for _ in range(min(usable,u*n-j)):
                slots[j%n].append(a)
                j+=1
        assert j==u*n and all(len(set(g))==len(g)==u for g in slots)
        for group in slots:
            for i,o in product(range(u),repeat=2):
                exponent=i-o
                k=u-1+exponent
                moment=0
                for a in group:
                    den=1
                    for b in group:
                        if a!=b:
                            den*=a-b
                    term=Fraction(a**k,den) if not mod else a**k*pow(den,-1,mod)%mod
                    moment+=term
                    if k==0:
                        assert term != 0
                        pole=max(pole,-exponent)
                if mod:
                    moment%=mod
                if exponent<=0:
                    assert moment==int(exponent==0)
                if exponent==1:
                    first_nonzero |= (moment!=0)
                equations+=1
    assert pole==max(sizes)-1
    # Lower theory also proves order 1 whenever q>0. Here each node group
    # contains distinct residues; their first moments cannot all coincide.
    assert first_nonzero or pole==0
    return equations


def small_native(u, n, k, mod):
    count=0
    for g0 in contexts(n,u,(n-1,)*(u+1)):
        g=[k+i-1 for i in g0]
        pairs=list(combinations(g,2))
        den={0:1}
        for a,b in pairs:
            den=times_binomial(den,a,b,mod)
        v=min(den)
        quotient={}
        for j,i in enumerate(g):
            pieces={0:(-1)**j}
            for a,b in pairs:
                if i not in (a,b):
                    pieces=times_binomial(pieces,a,b,mod)
            quotient[i]=pieces
            assert v-min(pieces) <= (u-1)*(k+u)
        for exponent in range(-(u-1),u):
            p=Counter()
            for a in g:
                for i,c in quotient[a].items():
                    p[i+(u-1+exponent)*a]+=c
            for i,c in den.items():
                if exponent==0:
                    p[i]-=c
            assert not any(c%mod for i,c in p.items() if i<v+k)
            count+=1
    return count


def main():
    report={"block_recurrence_entries":recurrence(),"moment_entries":{}}
    for mod in (0,11,13,17):
        report["moment_entries"][str(mod)]=sum(certificate(D,L,D+1,mod)
            for D in range(2,10) for L in range(D+1,2*D+1))
    report["moment_entries_total"]=sum(report["moment_entries"].values())
    report["small_native_additive_overhead_entries"]=sum(
        small_native(u,u+1,k,mod) for u in range(2,7)
        for k in (1,2,7) for mod in (2,3,5))
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()
