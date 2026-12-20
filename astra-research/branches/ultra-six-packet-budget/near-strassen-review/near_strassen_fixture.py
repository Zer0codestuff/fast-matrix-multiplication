#!/usr/bin/env python3
"""Small exact seed and structured certificates for near-Strassen flip hardness."""
from collections import Counter
from itertools import product, permutations
from math import isqrt, prod
import hashlib
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'two-flip-review'))
from two_flip_fixture import NCL, expand
from reduction_fixture import Probe
from orbit_fixture import rank, mat_rank


def seed():
    # Column order 00,01,10,11. Third leg transposes the usual output.
    a=[{0:1,3:1},{2:1,3:1},{0:1},{3:1},{0:1,1:1},{2:1,0:-1},{1:1,3:-1}]
    b=[{0:1,3:1},{0:1},{1:1,3:-1},{2:1,0:-1},{3:1},{0:1,1:1},{2:1,3:1}]
    c=[{0:1,3:1},{1:1,3:-1},{2:1,3:1},{0:1,1:1},{0:-1,2:1},{3:1},{0:1}]
    return list(zip(a,b,c))

def check_seed():
    D=seed(); T={(i*2+j,j*2+k,k*2+i):1 for i,j,k in product(range(2),repeat=3)}
    Q=expand(D)
    assert all(Q.get(q,0)==T.get(q,0) for q in product(range(4),repeat=3))
    for p in (2,3,5):
        for bank in zip(*D):
            rays=set(); rr=[]
            for f in bank:
                h=next(iter(f.values()))%p; g=tuple(sorted((i,x*pow(h,-1,p)%p) for i,x in f.items()))
                rays.add(g)
                rows=[{i%2:v for i,v in f.items() if i//2==j} for j in range(2)]
                rr.append(rank(rows,p))
            assert len(rays)==7 and sorted(rr)==[1]*6+[2]
    return 64

def strassen_terms(h):
    """Stream the signed ordinary terms, tensor factors in cyclic indices."""
    D=seed()
    for word in product(range(7),repeat=h):
        term=[]
        for leg in range(3):
            u={(0,0):1}
            for w in word:
                v={}
                for ((i,j),c),(p,d) in product(u.items(),D[w][leg].items()):
                    v[2*i+p//2,2*j+p%2]=c*d
                u=v
            term.append(u)
        yield term

def guards(n):
    l=isqrt(2*(n-1)-1)+1; pow2=[1<<i for i in range(n.bit_length())]
    safe=[j for j in range(7,n) if all(abs(j-p)>1 for p in pow2)]
    assert len(safe)>=3*l
    G=[]; P=[]; counts=Counter()
    def generic(m,r):
        col=1+r+counts[m,r];counts[m,r]+=1
        assert col<n
        return set(i*n+i for i in range(1,r+1))|{n+col}
    for family,i,variant in product(range(2),range(1,n),range(2)):
        q,r=divmod(2*(i-1)+variant,l)
        prof=(6,safe[q],safe[2*l+r]) if not family else (safe[l+q],6,safe[2*l+r])
        W=[1+((i-1+j)%(n-1)) for j in range(5)]
        special={0}|{p*n+p for p in W}
        if variant:special.add(i*n)
        G.append([special if m==family else generic(m,d) for m,d in enumerate(prof)])
        P.append(prof)
    assert len(set(P))==len(P)
    assert [z for z in permutations(range(3)) if {tuple(p[i] for i in z) for p in P}==set(P)]==[(0,1,2)]
    quot=[set(),set(),set()]
    for g,pr in zip(G,P):
        for m,S in enumerate(g):
            v=tuple(i for i in sorted(S) if i>=n)
            assert v and v not in quot[m];quot[m].add(v)
            assert all(mat_rank(S,n,p)==pr[m] for p in (2,3,5))
    W=[{1+((i-1+j)%(n-1)) for j in range(5)} for i in range(1,n)]
    assert not set.intersection(*W)
    assert all(set.intersection(*(v for v in W if i in v))=={i} for i in range(1,n))
    return G,P

def convolution(g,x,t,p):
    a=[x>>i&1 for i in range(4)]; b=[g>>i&1 for i in range(t)]
    c=[0]*(t+3)
    for i,ai in enumerate(a):
        for j,bj in enumerate(b):c[i+j]=(c[i+j]+ai*bj)%p
    return a+c

def stenciled_factor(n,shift,f,anchor):
    D={(i,i+shift+k):c for k,c in enumerate(f) if c for i in range(n-shift-k)}
    D[anchor]=1
    return D

def check_stencil(n,anchors,ordinary_core=False):
    t=max(1,(anchors-1).bit_length()); d=4*(1+t) if ordinary_core else t+7
    shift=n//4
    assert n-shift-d>n//2+1 and n-shift+1<n-1
    assert all(sum((-1 if x.bit_count()%2 else 1) for x in range(16) if x&m==m)==0
               for m in range(16) if m.bit_count()<4)
    tested=0
    for p in (2,3,5):
        for g in sorted({0,1,anchors//2,anchors-1}):
            def f(x):
                if not ordinary_core:return convolution(g,x,t,p)
                a=[x>>i&1 for i in range(4)]
                return a+[b*(g>>i&1) for i in range(t) for b in a]
            v=[f(1<<i) for i in range(4)]
            for x in range(1,16):
                ff=f(x)
                assert ff==[sum(v[i][j] for i in range(4) if x>>i&1)%p for j in range(d)]
                F=stenciled_factor(n,shift,ff,(0,shift+1))
                A={}
                for (i,j),c in F.items():A.setdefault(i,{})[j]=c
                r=rank(A.values(),p)
                assert n-shift-d<=r<=n-shift+1
                tested+=1
    return dict(feature_width=d,minimum_residual_rank=n-shift-d,maximum_residual_rank=n-shift+1,
                exact_affine_and_rank_probes=tested)

def sample(n=256):
    h=n.bit_length()-1; assert 2**h==n and h>=4
    H=NCL([(0,1),(1,2),(2,3),(0,3),(0,4),(1,4),(2,5),(3,5),(4,5)],[1]*4+[2]*5)
    assert max(H.shape)<n
    s=n//4; u=(0,s+1,2*s+2)
    assert all(rank(({x%s:1} for x in u),p)==3 for p in (2,3,5))
    G,P=guards(n)
    M=sum(abs(v) for v in H.base.values())+sum(prod(len(a) for a in g) for g in G)
    C=check_stencil(n,M)
    assert C['minimum_residual_rank']>max(max(p) for p in P)+1
    # The same aligned core and independent exterior circuit for the reduction.
    probe=Probe(H,4,9)
    R=27*sum(abs(v) for v in probe.base.values())
    D=check_stencil(n,R,ordinary_core=True)
    null_low=n-n//8-6; null_high=n-n//8+1
    assert null_low>D['maximum_residual_rank']+1 and null_high<n-1
    # Verify a full small Kronecker export rather than trusting its reshuffle.
    small=[tuple({i*4+j:v for (i,j),v in a.items()} for a in row) for row in strassen_terms(2)]
    T={(i*4+j,j*4+k,k*4+i):1 for i,j,k in product(range(4),repeat=3)}
    Q=expand(small)
    assert all(Q.get(q,0)==T.get(q,0) for q in product(range(16),repeat=3))
    return dict(side=n,nonzero_ordinary=n**3,all_brent_coefficients=n**6,
                exact_seed_coefficients=check_seed(),exact_tensor_square_coefficients=16**3,
                ordinary_background_products=7**h,seed_ranks_each_mode=[1]*6+[2],
                forbidden_background_image_flattening_rank_at_most=2,selected_image_flattening_rank=3,
                quotient_guards=len(G),guard_profile_max=max(max(p) for p in P),
                orbit_correction_anchors=M,orbit_correction_products=15*M,
                orbit_total=7**h+15*M+len(G)+3*H.R,orbit_color_certificate=C,
                ternary_probe_correction_anchors=R,ternary_probe_correction_products=15*R,
                ternary_total=7**h+15*R+15+3*H.R+5,ternary_color_certificate=D,
                probe_exterior_rank_range=[null_low,null_high],
                guard_profile_sha256=hashlib.sha256(repr(P).encode()).hexdigest())

if __name__=='__main__':print(json.dumps(sample(),sort_keys=True,separators=(',',':')))
