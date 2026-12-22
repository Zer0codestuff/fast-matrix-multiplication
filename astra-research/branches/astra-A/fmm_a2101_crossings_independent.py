#!/usr/bin/env python3
'''Independent normal contraction classification of separated rank-3 templates.
No dependence on A2099/A2100 code. All rings here are precisely F2.'''
from itertools import product, permutations, combinations
from collections import Counter


def rank2(v): return len(sums(v)).bit_length()-1


def sums(xs):
    s={0}
    for x in xs: s |= {x^z for z in s}
    return s


def coords(x,d): return tuple(j for j in range(d) if x>>j&1)


def triple(a,b,c,k=3):
    return sum(1<<(3*k*i+k*j+l) for i in coords(a,3) for j in coords(b,3) for l in coords(c,k))


def span2_normal(n,d): return {x for x in range(1,1<<d) if (x&n).bit_count()%2==0}


def solve_powers(cols, targets):
    dic={0:[0]}
    for i,x in enumerate(cols):
        ant={k:v[:] for k,v in dic.items()}
        for k,v in ant.items():dic.setdefault(k^x,[]).extend(t+(1<<i) for t in v)
    if all(t in dic for t in targets):yield from product(*(dic[t] for t in targets))


def decode(xs,n): return tuple(sum((x>>i&1)<<j for j,x in enumerate(xs)) for i in range(n))


def rank_cube_table():
    gens=[sum(1<<(4*i+2*j+l) for i in coords(a,2) for j in coords(b,2) for l in coords(c,2)) for a,b,c in product(range(1,4),repeat=3)]
    R={0:0}
    for r in range(1,4):
        for G in combinations(gens,r):
            v=0
            for g in G: v^=g
            R.setdefault(v,r)
    assert len(R)==256
    return R


def pure():
    # First-basis GL3 only for Delta. Use fixed C letters as the independent
    # first arguments, and direct hex support rather than sparse Gaussian.
    Cs=[1,2,3,4,5,6,7]
    for n in range(4,8):
        N=S=Z=0
        for C in combinations(Cs,n):
            if rank2(C)!=3:continue
            for A in permutations(Cs,n):
                N+=1
                keys=[sum(1<<(3*i+j) for i in coords(a,3) for j in coords(c,3)) for a,c in zip(A,C)]
                for Btrans in solve_powers(keys,(1,16,256)):
                    S+=1
                    B=decode(Btrans,n)
                    if 0 not in B and len(set(B))==n: Z+=1
        print('pure',n,'pairs',N,'affine solutions',S,'hits',Z,flush=True)
        assert Z==0


def impure():
    R=rank_cube_table()
    count=0
    for k,H in ((1,(1,1,1)),(2,(1,1,2)),(2,(1,2,3)),(3,(1,2,4))):
        T=0
        for i,c in enumerate(H):T^=triple(1<<i,1<<i,c,k)
        L=range(1,1<<k);counter=Counter()
        for an,bn in product(range(1,8),repeat=2):
            A=tuple(sorted(set(range(1,8))-span2_normal(an,3)));B=tuple(sorted(set(range(1,8))-span2_normal(bn,3)))
            target=[sum(((an>>i&1)<<i) | ((bn>>i&1)<<(3+i))
                        for i,h in enumerate(H) if h>>l&1) for l in range(k)]
            for q in range(1,min(4,len(L))+1):
                for a,b in product(combinations(A,q),permutations(B,q)):
                    K=[bi|(ai<<3) for ai,bi in zip(a,b)]
                    for X in solve_powers(K,target):
                        C=decode(X,q)
                        if 0 in C or len(set(C))!=q:continue
                        v=T
                        for ai,bi,ci in zip(a,b,C):v^=triple(ai,bi,ci,k)
                        counter['partials',q]+=1
                        g=[0]*9
                        for i,j in product(range(3),repeat=2):g[i*3+j]=(v>>(k*(3*i+j))) & ((1<<k)-1)
                        W=sums(g)-{0};d=len(W).bit_length()
                        if d not in (1,2) or W.intersection(C):continue
                        x=sorted(span2_normal(an,3))[:2];y=sorted(span2_normal(bn,3))[:2];z=sorted(W)[:2]
                        E={};size=0
                        for ai,bi,ci in product(x,y,z):
                            t=triple(ai,bi,ci,k);e=1<<size;size+=1
                            while t and t.bit_length() in E:
                                v1,e1=E[t.bit_length()];t^=v1;e^=e1
                            assert t;E[t.bit_length()]=(t,e)
                        v0=v;e=0
                        while v0:
                            t,e1=E[v0.bit_length()];v0^=t;e^=e1
                        # d=1 still need both A and B marginal ranks exactly 2.
                        if d==1:
                            if e not in (6,7,9,11,13,14):continue
                            r=2
                        else:
                            FF=[set() for i in range(3)]
                            for f,g,h in product(range(2),repeat=3):
                                if e>>(4*f+2*g+h)&1:
                                    FF[0].symmetric_difference_update({(g,h,f)})
                                    FF[1].symmetric_difference_update({(f,h,g)})
                                    FF[2].symmetric_difference_update({(f,g,h)})
                            if any(rank2([sum(1<<l for l in range(2) if (i,j,l) in V) for i,j in product(range(2),repeat=2)])!=2 for V in FF):continue
                            r=R[e]
                        counter['fit',q,r]+=1
                        if q+r>=4:
                            count+=1
                            print('witness',k,H,q,r,a,b,C,hex(v),flush=True)
        print('impure',k,H,sorted(counter.items()),flush=True)
    print('total impure gain',count,flush=True)

if __name__=='__main__':
    impure()
    pure()
