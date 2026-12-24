"""Exact literal triple-star controls; finite fixtures complement the proof."""
from itertools import product, combinations
from collections import Counter
from math import isqrt, prod
from random import Random
import json
rng=Random(6202624)
counts=Counter()
# Event (p,bank,v); bank 0=A and 1=C. Identity hash fixture c=b XOR j.
# Rows 0,1; columns 0,1; two bucket views; all pairs legal. Not an asymptotic shy-rate fixture.
def bucket(b,j): return b ^ j
def lookup(c,b): return c ^ b
def choices(b,j,op):
    if op=='I': return ((b,j),)
    if op=='L': return ((0,lookup(bucket(b,j),0)),(1,lookup(bucket(b,j),1)))
    return ((1-b,1-j),)
def events(r):return tuple(product(range(r),range(2),range(2)))
def assignment(low):
    A=sorted((p,v) for p,l,v in low if l==0)
    C=sorted((p,v) for p,l,v in low if l==1)
    if not A:return {1:C[0]} if C else {}
    if not C:return {0:A[0]}
    for a,c in product(A,C):
        if a!=c:return {0:a,1:c}
    return None

def expand_ic(P):
    P=tuple(P);yield ((-1)**len(P),frozenset(),frozenset(P))
    for q in range(1,len(P)+1):
        for J in combinations(P,q):yield ((-1)**(q+1),frozenset(J),frozenset())
def refined(r):
    P=events(r)
    for sign,L,E in expand_ic(P):
        if L and assignment(L) is None:
            assert len(L)==2
            for s,l,e in expand_ic(set(P)-set(L)):
                yield sign*s,L|l,e
        else:yield sign,L,E

def event_status(L,E,event):return 'L' if event in L else ('E' if event in E else 'I')
# Algebraic verifier independent of data values: L=I+E with I symbol 1 (coefficient identity),
# expand into all elementary E/I subset monomials, check exact coefficient cancellation.
for r in range(1,4):
    P=events(r);coeff=Counter();high=low=0
    for sign,L,E in refined(r):
        if E:
            high+=1
            assert E|L==frozenset(P)
            if L:
                assert len(L)==2
                p0,_,v0=next(iter(L))
                assert {(p0,l,v0) for l in range(2)}==set(L)
                assert {(p0,l,1-v0) for l in range(2)}<=E
            else:assert E==frozenset(P)
        else:
            low+=1;assert L and assignment(L) is not None
        Z=tuple(L)
        for q in range(len(Z)+1):
            for K in combinations(Z,q):coeff[frozenset(K)|E]+=sign
        counts['symbolic_patterns']+=1
    assert coeff[frozenset()]==1 and all(v==0 for A,v in coeff.items() if A)
    assert high==1+2*r
    counts['all_symbolic_monomials']+=len(coeff)

# Target has six binary fields per group: a,b1,b2,ja1,ja2,jc1,jc2 = seven,
# and a possible binary singleton w. Factor omits actual group i or full leaf, or w.
def center(p):return 7*p

def view(target,r,bank,selected):
    z=list(target)
    for (p,l,v),(b,j) in selected.items():
        assert l==bank
        z[7*p+1+v]=b;z[7*p+3+2*l+v]=j
    return tuple(z)
def omitted(p,l,r):
    if l==2:return {7*p,7*p+1,7*p+2}
    if l==3:return {7*r+p}
    return {7*p+3+2*l,7*p+4+2*l}
def factor(z,p,l,r,inner):
    # Nonfactorized deterministic small exact integer table indexed ONLY by own visible coords.
    skip=omitted(p,l,r);n=41+31*p+17*l+13*inner
    for i,x in enumerate(z):
        if i not in skip:n=(n*31+7*x+3*i+1)%997
    return (n*n+13*n+inner)%17-8

def factors_of(r,e,l):
    a=[(p,l) for p in range(r)]
    return a+([(p,3) for p in range(e)] if l==0 else [])
def bank_product(z,r,e,l,inner):return prod(factor(z,p,b,r,inner) for p,b in factors_of(r,e,l))
def bank_value(target,r,e,l,L,E,inner):
    active=[(p,l,v) for p,v in product(range(r),range(2))]
    opts=[choices(target[7*p+1+v],target[7*p+3+2*l+v],event_status(L,E,(p,l,v))) for p,l,v in active]
    return sum(bank_product(view(target,r,l,dict(zip(active,opts0))),r,e,l,inner) for opts0 in product(*opts))
def term(target,r,e,L,E,M):
    return sum(bank_value(target,r,e,0,L,E,z)*bank_value(target,r,e,1,L,E,z)*bank_product(target,r,e,2,z) for z in range(M))
def exact(target,r,e,M):return term(target,r,e,frozenset(),frozenset(),M)

# Whole coefficient identity: complete one-group tensors and selected two-group with singleton.
for r,e,targets,M in [(1,0,list(product(range(2),repeat=7)),2),
                       (2,1,[tuple(rng.randrange(2) for _ in range(15)) for _ in range(96)],2),
                       (3,0,[tuple(rng.randrange(2) for _ in range(21)) for _ in range(5)],1)]:
    parts=list(refined(r))
    for target in targets:
        got=sum(s*term(target,r,e,L,E,M) for s,L,E in parts)
        assert got==exact(target,r,e,M)
        counts['whole_outputs']+=1
        counts['whole_term_evaluations']+=len(parts)*M

# High omission: use arbitrary globally padded row choices for E; actual L partners on fixed slot.
# For other b values compute lookup anew; merged factor on its OWN group must not change.
for r,e in [(1,1),(2,2),(3,0)]:
    for sign,L,E in refined(r):
        if not E:continue
        for _ in range(24):
            x=tuple(rng.randrange(2) for _ in range(7*r+e))
            p_ex,v_ex=((-1,-1) if not L else (next(iter(L))[0],next(iter(L))[2]))
            partner={event:rng.randrange(2) for event in events(r)}
            # Both L and E fixed inner rows; E invalid if equals row (mask separate).
            def get_views(t):
                opts={l:{} for l in range(2)}
                ok=True
                for p,l,v in events(r):
                    bp=partner[p,l,v];b=t[7*p+1+v];j=t[7*p+3+2*l+v]
                    opts[l][p,l,v]=(bp,lookup(bucket(b,j),bp))
                    if (p,l,v) in E and bp==b:ok=False
                va,vc=(view(t,r,l,opts[l]) for l in range(2));return va,vc,ok
            def merges(t,inner):
                va,vc,ok=get_views(t)
                vals=[factor(t,p,2,r,inner)*factor(va,p,0,r,inner)*factor(vc,p,1,r,inner) for p in range(r)]
                vals +=[factor(va,p,3,r,inner) for p in range(e)]
                assert prod(vals)==bank_product(t,r,e,2,inner)*bank_product(va,r,e,0,inner)*bank_product(vc,r,e,1,inner)
                return vals,ok
            vals,ok=merges(x,0)
            for p in range(r):
                free=[7*p+1+v for v in range(2) if (p,v)!=(p_ex,v_ex)]
                assert free
                for choices0 in product(range(2),repeat=len(free)):
                    y=list(x)
                    for i,b in zip(free,choices0):y[i]=b
                    vals2,_=merges(tuple(y),0)
                    assert vals2[p]==vals[p],(L,E,p,x,y)
                    counts['high_merge_omissions']+=1

# Literal projection index and final exterior/fixed labels. For each free bank parameter verify
# its own factor independent (tested on raw exact bank value, not just label abstraction).
def bank_key(target,r,l,L,z):
    out=[]
    skip=set()
    for p,ll,v in L:
        if ll!=l:continue
        b=7*p+1+v;j=7*p+3+2*l+v
        skip.update((b,j));out.append((p,v,bucket(target[b],target[j])))
    out.sort();return (tuple(out),tuple((i,x) for i,x in enumerate(target) if i not in skip),z)
def final_map(target,r,e,L):
    ass=assignment(L);assert ass
    skip=set();batch=[];axes=[]
    for p in range(r):
        i=7*p;skip.add(i);axes.append(target[i])
    for l in range(2):
        if l not in ass:
            for p in range(r):
                ii=7*p+3+2*l;skip|={ii,ii+1};axes.append(tuple(target[ii:ii+2]))
        else:
            p,v=ass[l];i=7*p+1+v;j=7*p+3+2*l+v
            skip|={i,j};batch.append(bucket(target[i],target[j]));axes.append(target[i])
    if 0 not in ass:
        for p in range(e):skip.add(7*r+p);axes.append(target[7*r+p])
    batch.extend((i,x) for i,x in enumerate(target) if i not in skip)
    return tuple(batch),tuple(axes)
for r,e in [(1,0),(1,1),(2,0)]:
    patterns=[L for sign,L,E in expand_ic(events(r)) if L and assignment(L) is not None]
    if r==2:patterns=rng.sample(patterns,24)
    for L in patterns:
        ass=assignment(L);seen=set();proj=[set(),set()]
        if r==1:
            xx=list(product(range(2),repeat=7*r+e))
        else:xx=[tuple(rng.randrange(2) for _ in range(7*r+e)) for _ in range(1000)]
        for t in xx:
            key=final_map(t,r,e,L);seen.add(key)
            for l in ass:
                proj[l].add(bank_key(t,r,l,L,0))
            for l,(p,v) in ass.items():
                i=7*p+1+v;j=7*p+3+2*l+v;y=list(t);y[i]^=1;y[j]^=1;y=tuple(y)
                assert bank_key(t,r,l,L,0)==bank_key(y,r,l,L,0)
                assert bank_value(t,r,e,l,L,frozenset(),0)==bank_value(y,r,e,l,L,frozenset(),0)
                assert final_map(t,r,e,L)[0]==final_map(y,r,e,L)[0]
                counts['low_omission_checks']+=1
        assert len(seen)==len(set(xx))
        if r==1:
            for l in ass:
                d=sum(ll==l for p,ll,v in L)
                assert len(proj[l])==len(xx)//2**d
                counts['literal_projection_volume']+=len(proj[l])
        counts['final_reconstruction_checks']+=len(xx)

# Fixed-small-count identity/volume: independent small pairs and extra long axes. Use binary row,
# column hash fixture, each low partner view counts once. Factor omission: U_p reads only its
# inner row and a on U projection; V_p misses a or i; Uproj independent actual view.
for m in (1,2):
    for l in range(1,m+1):
        B=R=N=2;A=2;Cb=B*N//R
        # Exterior original each pair A*B*N, projected active A*Cb, identity full i and j.
        original=(A*B*N)**m
        assert (A*Cb)**l*(A*B*N)**(m-l)*R**l==original
        seen=set()
        for x in product(range(2),repeat=3*m):
            key=[]
            for p in range(m):
                a,b,j=x[3*p:3*p+3]
                if p<l:key.extend((a,bucket(b,j),b))
                else:key.extend((a,b,j))
            assert tuple(key) not in seen;seen.add(tuple(key))
        assert len(seen)==original
        counts['fixed_small_count_rows']+=len(seen)

# Exact rational/log-budget checks without constructing arity-sized dyadic powers (metadata
# is stored by exponent, not expanded denominator billions of bits). Integer bit lengths
# are sufficient for every stated strict inequality.
from fractions import Fraction as F
C=2**24;D=2**18;Cp=2**36
for j in range(2,8193):
    m=min(2,j-1);j0=j-m
    if j>2*m:
        # t bound gives 5*(t/2)^2 < (t*cchild/(10^4*m))/(200*r*) after cancellation.
        assert F(5,4*10**9*m*m)<F(1,10**4*m*200*max(m,2))
        # alpha <= rho old a_{m+1}/2; denominator constant-order with max old exponent.
        den=2*10**4*m*(m+2)**(4096*(m+1))
        assert den.bit_length()<D*m
        assert F(1,10000)+F(m*(10*max(m,2)+1),10**4*m*10*max(m,2))<F(1,4)
    if j>=24:
        r,e=divmod(j,3);s=r+e;jmax=2*r+e+1
        assert 6*(2*s)<=5*j
        assert (10**15*j**3).bit_length()<=C*j-2*C*s-D*jmax
        assert 2*s>=jmax-1 and s<j and jmax<j
        assert F(5,10**8*j*j)<F(1,2*10**6*j*j)
        assert F(1,1000)+2*r*F(10*j+1,10*j)<F(10**4*j,4)
        # special threshold child c and target alpha vs small-scale child
        assert 2*C*s-D*jmax>(10**9*4).bit_length()
    counts['parameter_ledgers']+=1

def ceil_sqrt(x):return isqrt(x-1)+1
for t in list(range(64,16385))+[2**a-1 for a in range(15,31)]+[2**a for a in range(15,31)]:
    ell=t.bit_length()  # ceil log2(t+1)
    m=ceil_sqrt((t+ell-1)//ell);h,s=t//m,(t+m-1)//m
    assert m>=4 and 9*h*h>=t*ell and (s-1)**2<=t*ell
    Et=ceil_sqrt(Cp*Cp*t*ell)
    assert Et-100>=5+h.bit_length()+C*s
    rp=h//600+1;j=t-rp;el=j.bit_length();Ej=ceil_sqrt(Cp*Cp*j*el)
    # monotonic difference at minimum r, polynomial denominator upper uniform all r<=t.
    assert Et-Ej-100>(7200*t*t*(4*t+1)).bit_length()
    counts['balanced_ledgers']+=1
print(json.dumps(dict(sorted(counts.items())),sort_keys=True,indent=2))
