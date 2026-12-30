#!/usr/bin/env python3
"""Small exact falsification replay, not an expander generation or timing benchmark."""
from itertools import product
from collections import defaultdict, Counter
from functools import lru_cache
import random, math
rng=random.Random(2304)
zero=(0,0,0,0)
def add(a,b): return tuple((x+y)%16 for x,y in zip(a,b))
def neg(a): return tuple(-x%16 for x in a)
def mul(a,b):
    return ((a[0]*b[0]+a[1]*b[2])%16,(a[0]*b[1]+a[1]*b[3])%16,
            (a[2]*b[0]+a[3]*b[2])%16,(a[2]*b[1]+a[3]*b[3])%16)
def randv(): return tuple(rng.randrange(16) for _ in range(4))
def accum(d,i,v):
    a=add(d.get(i,zero),v)
    if a==zero:d.pop(i,None)
    else:d[i]=a
def sub(A,B):
    r=dict(A)
    for k,v in B.items():accum(r,k,neg(v))
    return r
@lru_cache(None)
def primes(n):
    if n<=0:return ()
    N=max(20,int(2*n*(math.log(n+1)+math.log(math.log(n+2)+1)))+20)
    while True:
        sieve=bytearray(b'\x01')*(N+1);sieve[:2]=b'\x00\x00'
        for i in range(2,math.isqrt(N)+1):
            if sieve[i]:sieve[i*i::i]=b'\x00'*((N-i*i)//i+1)
        p=tuple(i for i,v in enumerate(sieve) if v)
        if len(p)>=n:return p[:n]
        N*=2
def groups(M,L,H):
    m=1+max(2*L,H+L)*((max(2,M)-1).bit_length())
    ps=primes(m)
    # Exact replay optimization: every p>=M induces precisely identical
    # local sums/votes (z is in [0,M)). Weight one representative by count.
    small=[(p,1) for p in ps if p<M]
    return small+([(next(p for p in ps if p>=M),m-len(small))] if len(small)<m else []),m
def makebits(nx,ny):
    # Independent x/y bit strings, including zero-width singleton axis.
    bx=(nx-1).bit_length(); by=(ny-1).bit_length(); B=bx+by
    def bits(z):
        x=z%nx;y=z//nx
        return x | (y<<bx)
    def decode(b):
        x=b&((1<<bx)-1);y=b>>bx
        return x+nx*y if x<nx and y<ny else None
    return bits,decode,B
def local_measure(v,p,bits,B):
    out={}
    for z,a in v.items():
        r=z%p; label=bits(z)
        accum(out,(r,-1),a)
        for b in range(B):
            if label>>b&1:accum(out,(r,b),a)
    return out
def local_recover(panel,ps,m,M,L,bits,decode,B,legal):
    votes=defaultdict(Counter)
    for p,w in ps:
        a=panel[p]
        for (r,tag),v in a.items():
            if tag!=-1:continue
            label=0
            for b in range(B):
                bit=a.get((r,b),zero)
                if bit==v:label|=1<<b
                elif bit!=zero:break
            else:
                z=decode(label)
                if z is not None and 0<=z<M and z%p==r and legal(z):
                    votes[z][v]+=w
    F={z:v for z,vs in votes.items() for v,count in vs.items() if 2*count>m}
    if len(F)>L:return None
    if any({k:v for k,v in panel[p].items() if k[1]==-1}!=
           {k:v for k,v in local_measure(F,p,bits,B).items() if k[1]==-1} for p,w in ps):return None
    return F
def replay_locals():
    count=0; reject=0
    for nx,ny in [(31,1),(3,7),(4,9),(1,23)]:
        M=nx*ny;bits,decode,B=makebits(nx,ny); L,H=3,7
        ps,m=groups(M,L,H)
        for s in range(0,13):
            for _ in range(4):
                v={z:randv() for z in rng.sample(range(M),s)}
                v={z:a for z,a in v.items() if a!=zero}
                panel={p:local_measure(v,p,bits,B) for p,w in ps}
                F=local_recover(panel,ps,m,M,L,bits,decode,B,lambda z: True)
                if len(v)<=L:assert F==v
                if len(v)<=H and F is not None:assert F==v
                reject+=F is None;count+=1
                # Independently re-encode deliberately unequal small guesses.
                cand={z:randv() for z in rng.sample(range(M),min(L,M))}
                if len(v)<=H and cand!=v:
                    assert any({r:a for (r,b),a in panel[p].items() if b==-1} !=
                               {r:a for (r,b),a in local_measure(cand,p,bits,B).items() if b==-1}
                               for p,w in ps)
    return count,reject

def graph_recover(v,cells,M,nx,ny,L,H,rowcap,colcap,S):
    bits,decode,B=makebits(nx,ny);ps,m=groups(M,L,H);hat={}
    D=max(map(len,cells)); rounds=0
    allcells=sorted({b for a in cells for b in a})
    for i in range(S.bit_length()):
        resid=sub(v,hat)
        loads=defaultdict(dict)
        for z,a in resid.items():
            for b in cells[z]:loads[b][z]=a
        F={}
        bad=0
        for b in allcells:
            truth=loads[b]
            panel={p:local_measure(truth,p,bits,B) for p,w in ps}
            guess=local_recover(panel,ps,m,M,L,bits,decode,B,lambda z,b=b:b in cells[z])
            if len(truth)<=L:assert guess==truth
            if guess is not None:
                if guess!=truth:
                    assert len(truth)>H;bad+=len(guess)
                for z,a in guess.items():F.setdefault(z,a)
        s=len(resid)
        assert bad*H<=L*D*s
        e=len(sub(resid,F))
        assert e*L*H<=D*s*H+L*L*D*s
        for z,a in F.items():accum(hat,z,a)
        # Row x then column y, then global cardinality, all deterministic.
        for axis,cap in [(lambda z:z%nx,rowcap),(lambda z:z//nx,colcap),(lambda z:0,S)]:
            counts=Counter()
            for z in sorted(hat):
                counts[axis(z)]+=1
                if counts[axis(z)]>cap:del hat[z]
        assert len(sub(v,hat))<=4*e
        rounds+=1
        if not sub(v,hat):break
    assert hat==v
    return rounds

def hall_cases():
    # Genuine repeated hub + private-leaf Hall graphs, including heavy hub.
    # This regular construction has D=2, not a random expander or performance baseline.
    rounds=0
    for N,s in [(140,100),(71,60),(19,7)]:
        v={z:randv() for z in rng.sample(range(N),s)}
        v={z:a for z,a in v.items() if a!=zero}
        cells=[(0,j+1) for j in range(N)]
        rounds+=graph_recover(v,cells,N,N,1,32,1024,1,s,s)
    # A two-leg product of hub/private Hall graphs; all four cells per entry genuine.
    nx,ny=7,9; M=nx*ny
    for _ in range(4):
        v={z:randv() for z in rng.sample(range(M),25)}
        v={z:a for z,a in v.items() if a!=zero}
        dx=max(Counter(z%nx for z in v).values())
        dy=max(Counter(z//nx for z in v).values())
        cells=[tuple(product((0,z%nx+1),(0,z//nx+1))) for z in range(M)]
        rounds+=graph_recover(v,cells,M,nx,ny,64,4096,dx,dy,len(v))
    return rounds

def heavy_alias():
    # For totals alone, a false acceptance can genuinely occur at very high load.
    # Over F2, product(1+X^p) is zero in every quotient X^p=1.
    # Test the actual prescribed prime count; bit decoder need not emit this candidate.
    M=2**18;L,H=1,2
    ps=primes(1+(H+L)*(M-1).bit_length())
    poly=1
    for p in ps:poly^=poly<<p
    indices=[i for i in range(poly.bit_length()) if poly>>i&1]
    z=poly.bit_length()
    assert z<M and len(indices)+1>H
    for p in ps:
        parity=Counter(i%p for i in indices)
        assert all(v%2==0 for v in parity.values())
    # Adding X^z creates a heavy signal whose totals equal singleton {z:1}.
    return len(indices)+1,len(ps),z

def heavy_two_axis_alias():
    # A real false accept on *all used* residue totals and bit tags, over F2,
    # for the local caps L=1,H=2. A product kernel has a(x), b(y)
    # whose residue totals individually vanish. Every used tag is
    # a_bit * b_total or a_total * b_bit (cyclic convolution at p),
    # and thus zero. We verify the factors without materializing the
    # enormous support. Cross-tag bit×bit blocks are not used by decoder.
    nx=ny=2**15; M=nx*ny; L,H=1,2
    ps=primes(1+(H+L)*(M-1).bit_length())
    poly=1
    for p in ps:poly^=poly<<p
    indices=[i for i in range(poly.bit_length()) if poly>>i&1]
    z=poly.bit_length()
    assert z<nx and len(indices)**2+1>H
    for p in ps:
        # Each total set is truly zero, even when p divides nx.
        assert all(v%2==0 for v in Counter(x%p for x in indices).values())
        assert all(v%2==0 for v in Counter(nx*y%p for y in indices).values())
    # Truth = a⊗a + unit at (z,z). Disjoint from product support.
    # Therefore all used local sketch coordinates equal singleton.
    # Real decoder on this identical panel accepts the singleton.
    bits,decode,B=makebits(nx,ny)
    tag=z+nx*z
    # Use the element (8,0,0,0) of additive order 2 in M2(Z/16)
    # to identify F2 with an additive subgroup in our replay decoder.
    F={tag:(8,0,0,0)}
    gps,m=groups(M,L,H)
    panel={p:local_measure(F,p,bits,B) for p,w in gps}
    assert local_recover(panel,gps,m,M,L,bits,decode,B,lambda z: True)==F
    return len(indices)**2+1,len(ps),z

def charge_bad_proposals():
    # Actual D=2,L=32,H=1024, adversarial allowed heavy bad lists independent
    # of whether this particular full bit sketch emits one.
    N=1400;s=1200;L=32;H=1024;D=2
    truth={z: (1,0,0,0) for z in range(s)}
    # common hub load s>H issues L entries; half overwrite true values,
    # half target absent coordinates. All private cells report correctly.
    F={z:(2,1,0,0) for z in range(L//2)}
    F.update({z:(3,0,0,0) for z in range(s,s+L//2)})
    for z,a in truth.items():F.setdefault(z,a)
    e=len(sub(truth,F))
    assert e==L and e<=s/8
    for z in sorted(F,reverse=True)[s:]:del F[z]  # adversarial total-cap deletion
    assert len(sub(truth,F))<=2*e
    return s,e,len(sub(truth,F))

def separable_replay():
    # Independent two-factor contraction for a subset of fixed prime-pair/bit blocks.
    # Use noncommuting M_2(Z/16) multiplication and check p|nx and cross-prime block.
    nx,ny,w=4,3,2
    A={(x,k):randv() for x in range(nx) for k in range(w)}
    B={(k,y):randv() for k in range(w) for y in range(ny)}
    C={}
    for x,y,k in product(range(nx),range(ny),range(w)):
        accum(C,(x,y),mul(A[x,k],B[k,y]))
    assert any(mul(a,b)!=mul(b,a) for a,b in product(A.values(),B.values()))
    qpr=(2,3,5)
    ltags=[-1,0,1];rtags=[-1,0,1]
    left={x:[(b,p,x%p,t) for b in (0,x+1) for p in qpr for t in ltags if t==-1 or x>>t&1] for x in range(nx)}
    right={y:[(c,p,nx*y%p,t) for c in (0,y+1) for p in qpr for t in rtags if t==-1 or y>>t&1] for y in range(ny)}
    HA={};BQ={};direct={}
    for (x,k),a in A.items():
        for l in left[x]:accum(HA,(l,k),a)
    for (k,y),b in B.items():
        for r in right[y]:accum(BQ,(k,r),b)
    for (x,y),v in C.items():
        for l,r in product(left[x],right[y]):accum(direct,(l,r),v)
    via={}
    byk=defaultdict(list)
    for (k,r),b in BQ.items():byk[k].append((r,b))
    for (l,k),a in HA.items():
        for r,b in byk[k]:accum(via,(l,r),mul(a,b))
    assert via==direct
    comparisons=0
    for b,c,p in product(range(nx+1),range(ny+1),qpr):
        bits,decode,Bn=makebits(nx,ny)
        local={x+nx*y:v for (x,y),v in C.items() if b in (0,x+1) and c in (0,y+1)}
        expect=local_measure(local,p,bits,Bn);got={}
        for r,a in product(range(p),range(p)):
            d=(r-a)%p
            for t in [-1,0,1]:
                v=via.get(((b,p,a,t),(c,p,d,-1)),zero)
                accum(got,(r,t),v);comparisons+=1
            for t in [0,1]:
                v=via.get(((b,p,a,-1),(c,p,d,t)),zero)
                accum(got,(r,2+t),v);comparisons+=1
        assert got==expect
    return len(via),comparisons
if __name__=="__main__":
    print("local cases, rejected",replay_locals(),flush=True)
    print("Hall correction iterations",hall_cases(),flush=True)
    print("heavy false-certification witness (load, prime count, singleton)",heavy_alias(),flush=True)
    print("heavy false accept on used two-axis bits/totals (support, primes, singleton axis)",heavy_two_axis_alias(),flush=True)
    print("bad proposal stress (truth size, errors before/after pruning)",charge_bad_proposals(),flush=True)
    print("noncommutative separable replay (nonzero compressed entries, residue-tag reads)",separable_replay(),flush=True)
    print("PASS")
