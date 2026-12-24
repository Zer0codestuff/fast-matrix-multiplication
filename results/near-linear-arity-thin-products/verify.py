from fractions import Fraction as F
from itertools import product, combinations
from functools import reduce
from math import prod, comb
import json, random

def bits(x,n): return tuple((x >> t) & 1 for t in range(n))
def encode(b): return sum(x << t for t,x in enumerate(b))

# Exhaust all binary trees with depth <=3 and small coordinate universe.
def trees(pool,d):
    if d==0: yield [(( ),( ))]; return
    for q in pool:
        rest=tuple(x for x in pool if x!=q)
        for left in trees(rest,d-1):
            for right in trees(rest,d-1):
                yield [((q,)+w,(0,)+s) for w,s in left]+[((q,)+w,(1,)+s) for w,s in right]

def row(leaf,z):
    w,s=leaf
    return encode(tuple(z[t]^e for t,e in zip(w,s)))

def weight(A,B): return 1 << len(set(A[0]) & set(B[0]))
def moment(v,d):
    A=set(range(d))
    return F(sum(1<<len(A & set(B)) for B in combinations(range(v),d)),comb(v,d))

tree_checks=row_checks=moment_checks=0
for u,d in [(2,1),(3,2),(4,3)]:
    N=0; total=0
    for tree in trees(tuple(range(u)),d):
        N+=1
        total+=sum(weight(A,B) for A in tree for B in tree)
        for z in product((0,1),repeat=u):
            assert len({row(A,z) for A in tree})==len(tree); row_checks+=len(tree)
        tree_checks+=1
    m=F(total,N*(2**d)**2)
    assert m==1+sum(moment(u-j,d-j) for j in range(1,d+1))
    assert m<=1+d*moment(u,d);moment_checks+=1

# Small globally selected tuple families; use real ordered query codes.
# Two depth-2 blocks suffice to expose coincidence terms in overlap weights.
base_tree=next(trees(tuple(range(3)),2))
cand=[(A[0]+tuple(t+4 for t in B[0]),A[1]+B[1]) for A,B in product(base_tree,repeat=2)]
W=max(F(sum(weight(A,B) for B in cand),len(cand)) for A in cand)
# This tiny fixture need not satisfy the asymptotic strict greedy inequality.
# Independently select a minimum greedy two-item family, check actual shyness below.
pick=[min(cand)]
pick.append(min((A for A in cand if A not in pick),key=lambda A:weight(A,pick[0])))
for z in product((0,1),repeat=8):
    assert len({row(A,z) for A in cand})==len(cand); row_checks+=len(cand)

# Hash actual bucket, view and inverse; no asymptotic sizes required in fixtures.
def make_hash(v,active,leaves):
    bs=1<<len(leaves[0][0]); buckets={};lookup={};h={}; cols={}; rowmap={}
    for c in range(1<<v):
        z=bits(c,v); bucket=[]
        for e,leaf in enumerate(leaves):
            b=row(leaf,z)
            w=leaf[0];y=encode(tuple(z[t] for t in range(v) if t not in w))
            key=(e,y)
            j=cols.setdefault(key,len(cols))
            assert (b,j) not in h
            h[b,j]=c;bucket.append((b,j))
            assert (c,b) not in lookup
            lookup[c,b]=j
        assert len({b for b,j in bucket})==len(leaves)
        assert len({j for b,j in bucket})==len(leaves)
        buckets[c]=tuple(bucket)
        rowmap[c]=frozenset(b for b,j in bucket)
    assert len(h)==bs*len(cols)
    shy={j:set() for j in range(len(cols))}
    for c,bucket in buckets.items():
        for b,j in bucket:
            shy[j].update(b2 for b2,j2 in bucket if b2!=b)
    active_groups={}
    for c in buckets:
        z=bits(c,v)
        active_groups.setdefault(tuple(z[t] for t in active),[]).append(c)
    cover=set(); bicliques=[];shy_checks=0
    for S in active_groups.values():
        J=rowmap[S[0]]
        for c in S:
            assert rowmap[c]==J
            for b in J:
                assert (c,b) not in cover; cover.add((c,b))
        bicliques.append((tuple(S),tuple(sorted(J))))
    assert cover==set(lookup)
    for (b,j),c in h.items():
        for bp in range(bs):
            jp=lookup.get((c,bp))
            valid=jp is not None and bp!=b
            if valid: assert bp in shy[j]
            shy_checks+=1
    # Compare shy union against actual leaf overlap bound, including same-block coincidences.
    inv={j:key for key,j in cols.items()}
    for j,S in shy.items():
        e=inv[j][0]
        assert len(S)<=sum(weight(leaves[e],L) for L in leaves if L!=leaves[e])
    return bs,len(cols),buckets,lookup,h,{j:tuple(sorted(S)) for j,S in shy.items()},bicliques,shy_checks

# A stress hash with distinct windows AND passive bits.
big=make_hash(8,(0,1,2,4,5,6),pick)
# The small full-contraction hash has repeated unsigned windows but opposite codes,
# exactly demonstrating the row-injective feature. Passive bit makes true bicliques.
smallleaves=[((0,),(0,)),((0,),(1,))]
B,nj,buckets,lookup,h,shy,bics,shy_checks=make_hash(2,(0,),smallleaves)
A=2; n=A*B; assert nj==n
c_to_bic={c:(S,J) for S,J in bics for c in S}
# Use all actual shy choices plus sentinel; invalid-row masks exercise padded lists.
shyp={j:S+(-1,) for j,S in shy.items()}
def shifted(x,p,c,bp):
    # Return shifted pair and validity; U_p own row remains fixed independently target b.
    i,j=x[2*p:2*p+2];aa=i//B
    jp=lookup.get((c,bp))
    valid=bp>=0 and jp is not None and bp != i%B
    return aa*B+(0 if bp<0 else bp), (0 if jp is None else jp), valid

def repl(x,p,new):
    a=list(x);a[2*p:2*p+2]=new;return tuple(a)

rng=random.Random(9181)
coeff_checks=pattern_checks=merge_checks=projection_checks=final_checks=identity_switch_checks=0
for k in (3,4,5,6):
    r=k//2;e=k%2
    dims=(n,)*(2*r)+((2,) if e else ())
    targets=list(product(*(range(d) for d in dims)))
    ar=[]
    for p in range(k):
        ar.append({(x,z):rng.randrange(-3,4) for x in product(*(range(d) for j,d in enumerate(dims) if j!=p)) for z in range(2)})
    def factor(p,x,z): return ar[p][x[:p]+x[p+1:],z]
    Uinds=tuple(2*p+1 for p in range(r))+((k-1,) if e else ())
    Vinds=tuple(2*p for p in range(r))
    def U(x,z): return prod(factor(p,x,z) for p in Uinds)
    def V(x,z): return prod(factor(p,x,z) for p in Vinds)
    def cvec(x): return tuple(h[x[2*p]%B,x[2*p+1]] for p in range(r))
    def direct(x,L,allE=False):
        cs=cvec(x);choices=[]
        for p,c in enumerate(cs):
            b,j=x[2*p]%B,x[2*p+1]
            if allE: choices.append(tuple((bp,jp) for bp,jp in buckets[c] if (bp,jp)!=(b,j)))
            elif p in L: choices.append(buckets[c])
            else: choices.append(((b,j),))
        total=0
        for Z in product(*choices):
            y=tuple(t for p,(bp,jp) in enumerate(Z) for t in ((x[2*p]//B)*B+bp,jp))+x[2*r:]
            total+=sum(U(y,z)*V(x,z) for z in range(2))
        return total
    patterns=[frozenset(p for p in range(r) if m>>p&1) for m in range(1,1<<r)]
    acc={x:0 for x in targets}
    # All-E term. Independently use shy lists, merged factor array omissions.
    for x in targets:
        cs=cvec(x);total=0
        for rows in product(*(shyp[x[2*p+1]] for p in range(r))):
            y=x;valid=True
            for p,bp in enumerate(rows):
                ip,jp,ok=shifted(x,p,cs[p],bp);y=repl(y,p,(ip,jp));valid &=ok
            if not valid: continue
            for z in range(2):
                fs=[]
                for p in range(r):
                    q=repl(x,p,((x[2*p]//B)*B+(1-x[2*p]%B),x[2*p+1]))
                    ip,jp,ok=shifted(q,p,cvec(q)[p],rows[p]);y2=repl(y,p,(ip,jp))
                    a=factor(2*p+1,y,z)*factor(2*p,x,z)
                    assert a==factor(2*p+1,y2,z)*factor(2*p,q,z);merge_checks+=1
                    fs.append(a)
                if e: fs.append(factor(k-1,y,z))
                total+=prod(fs)
        assert total==direct(x,(),True)
        acc[x]+=(-1)**r*total
    for L0 in patterns:
        L=tuple(sorted(L0));P=tuple(p for p in range(r) if p not in L0);memo={}
        def key(x,z):
            cs=cvec(x)
            return tuple((x[2*p]//B,cs[p]) for p in L),tuple(x[2*p:2*p+2] for p in P),x[2*r:],z
        for x in targets:
            cs=cvec(x);out=0
            for z in range(2):
                K=key(x,z)
                if K not in memo:
                    total=0
                    for lowrows in product(*(c_to_bic[cs[p]][1] for p in L)):
                        y=x
                        for p,bp in zip(L,lowrows):
                            y=repl(y,p,((x[2*p]//B)*B+bp,lookup[cs[p],bp]))
                        # Check each actual U factor at fully shifted coordinates.
                        for p,bp in zip(L,lowrows):
                            S,J=c_to_bic[cs[p]]
                            for c2 in S:
                                y2=repl(y,p,(y[2*p],lookup[c2,bp]))
                                assert factor(2*p+1,y,z)==factor(2*p+1,y2,z)
                        for p in P:
                            y2=repl(y,p,(y[2*p],(y[2*p+1]+1)%n))
                            assert factor(2*p+1,y,z)==factor(2*p+1,y2,z);identity_switch_checks+=1
                        total+=U(y,z)
                    memo[K]=total;projection_checks+=1
                # Second bank: identity target j becomes fixed batch; V omits full i.
                for p in P:
                    q=repl(x,p,((x[2*p]+1)%n,x[2*p+1]))
                    assert factor(2*p,x,z)==factor(2*p,q,z);identity_switch_checks+=1
                    assert key(q,z)!=K
                for p in L:
                    aa=x[2*p]//B;bb2,j2=buckets[cs[p]][0]
                    q=repl(x,p,(aa*B+bb2,j2));assert key(q,z)==K
                    q=repl(x,p,(((aa+1)%A)*B+x[2*p]%B,x[2*p+1]))
                    assert factor(2*p,x,z)==factor(2*p,q,z)
                out+=memo[K]*V(x,z);final_checks+=1
            assert out==direct(x,L)
            acc[x]+=(-1)**(len(L)+1)*out;pattern_checks+=1
    for x in targets:
        assert acc[x]==sum(U(x,z)*V(x,z) for z in range(2));coeff_checks+=1

budget=0
for r in range(2,301):
    for a in [F(1,6), F(1,2**30),F(1,10**70)]:
        beta=a/(10**7*r*r);rho=beta*a/(100*r);alpha=rho*a/100;sigma=(1+F(1,10*r))*rho
        assert 5*beta*beta<rho/(200*r)
        assert alpha+r*sigma<beta*a
        assert r*rho<beta*a and alpha<rho*a
        assert alpha==a**3/(10**11*r**3)
        for l in range(1,r+1):
            assert alpha-l*rho<0
            budget+=1
for k in range(4,2000):
    r=k//2;s=(k+1)//2
    assert 2*(s-2)<=k-2 and 2*(r+1-2)<=k-2
print(json.dumps(dict(tree_checks=tree_checks,row_checks=row_checks,moment_checks=moment_checks,
    hash_inverse_shy_checks=shy_checks+big[-1],global_pair_weight=str(W),coefficient_outputs=coeff_checks,
    pattern_checks=pattern_checks,merged_checks=merge_checks,projection_checks=projection_checks,
    identity_switch_checks=identity_switch_checks,finalChecks=final_checks,exact_budgets=budget),sort_keys=True))

# New direct full-tree conditional expectation and one-small-fiber exact controls.
from functools import lru_cache

def bd(n,j):
    return comb(n,j) if n>=0 and 0<=j<=n else 0

@lru_cache(None)
def indep_moment(u,d,P,Q):
    P=set(P);Q=set(Q);U=set(range(u))
    sizes=(len(P&Q),len(P-Q),len(Q-P),len(U-P-Q))
    den=bd(u-len(P),d-len(P))*bd(u-len(Q),d-len(Q))
    assert den>0
    num=0
    for v11,v10,v01,v00 in product(*(range(c+1) for c in sizes)):
        sp=v01+v00;sq=v10+v00
        num+=prod(comb(c,v) for c,v in zip(sizes,(v11,v10,v01,v00)))*bd(u-len(P)-sp,d-len(P)-sp)*bd(u-len(Q)-sq,d-len(Q)-sq)
    return F(num,den)

def brute_indep(u,d,P,Q):
    P=set(P);Q=set(Q);U=set(range(u))
    A=[P|set(A) for A in combinations(sorted(U-P),d-len(P))]
    B=[Q|set(B) for B in combinations(sorted(U-Q),d-len(Q))]
    return F(sum(1<<len(x&y) for x in A for y in B),len(A)*len(B))

completion_checks=0
for u,d in [(3,2),(4,2),(4,3),(5,3),(6,3)]:
    prefixes=[tuple(P) for l in range(d+1) for P in combinations(range(u),l)]
    for P,Q in product(prefixes,repeat=2):
        assert indep_moment(u,d,P,Q)==brute_indep(u,d,P,Q)
        completion_checks+=1

# Tree positions breadth-first, numbered 1..2^d-1; parent-before-child.
def full_assignments(u,d):
    B=1<<d
    def rec(T):
        node=len(T)+1
        if node==B:
            yield T;return
        path=set();x=node//2
        while x:
            path.add(T[x-1]);x//=2
        for c in range(u):
            if c not in path: yield from rec(T+(c,))
    yield from rec(())

def path_nodes(e,d):
    cur=1;out=[]
    for b in range(d-1,-1,-1):
        out.append(cur);cur=2*cur+((e>>b)&1)
    return out

@lru_cache(None)
def tree_cond_mean(u,d,T):
    B=1<<d
    paths=[path_nodes(e,d) for e in range(B)];tot=F(0)
    for e,f in product(range(B),repeat=2):
        if e==f: tot+=B;continue
        common=0
        while common<d and paths[e][common]==paths[f][common]: common+=1
        assert common>=1
        if paths[e][common-1]>len(T):
            tot+=(1<<common)*moment(u-common,d-common)
        else:
            P=tuple(sorted(T[q-1] for q in paths[e] if q<=len(T)))
            Q=tuple(sorted(T[q-1] for q in paths[f] if q<=len(T)))
            tot+=indep_moment(u,d,P,Q)
    return tot/(B*B)

conditional_tree_checks=greedy_choices=0
for u,d in [(3,2),(4,3)]:
    av={};cnt={}
    B=1<<d
    for T in full_assignments(u,d):
        sets=[set(T[q-1] for q in path_nodes(e,d)) for e in range(B)]
        w=F(sum(1<<len(A&B0) for A in sets for B0 in sets),B*B)
        for i in range(len(T)+1):
            t=T[:i];av[t]=av.get(t,F(0))+w;cnt[t]=cnt.get(t,0)+1
    # Uniform full tree distribution valid since every node at a fixed depth has same #choices.
    for T in av:
        assert tree_cond_mean(u,d,T)==av[T]/cnt[T]
        conditional_tree_checks+=1
    T=()
    while len(T)<B-1:
        node=len(T)+1;used=set();q=node//2
        while q:
            used.add(T[q-1]);q//=2
        prev=tree_cond_mean(u,d,T)
        T=min((T+(v,) for v in range(u) if v not in used),key=lambda T:tree_cond_mean(u,d,T))
        assert tree_cond_mean(u,d,T)<=prev;greedy_choices+=1
    assert tree_cond_mean(u,d,T)<=1+d*moment(u,d)

# One-small-exterior one-pair projection/correction with actual missing row in bucket.
leaves=[((0,1),(0,0)),((0,2),(1,0))]
Bs,js,bks,look,hh,sh,bi,shc=make_hash(4,(0,1,2),leaves)
assert Bs==4 and js==8 and len(bks[0])<Bs
rng2=random.Random(822)
small_coeff=small_projection=small_merge=small_invalid=0
for k in (3,4,5):
    for Ai in (1,2):
        dims=(Ai*Bs,js)+((2,)*(k-2))
        ys=list(product(*(range(d) for d in dims[2:])))
        ar2=[{(x,z):rng2.randrange(-3,4) for x in product(*(range(d) for q,d in enumerate(dims) if q!=p)) for z in range(2)} for p in range(k)]
        def f(p,x,z): return ar2[p][x[:p]+x[p+1:],z]
        def U0(x,z): return prod(f(p,x,z) for p in range(1,k))
        memo={}
        for aa,c,y,z in product(range(Ai),bks,ys,range(2)):
            val=0
            for bp in range(Bs):
                jp=look.get((c,bp))
                if jp is None: small_invalid+=1;continue
                q=(aa*Bs+bp,jp)+y
                val+=U0(q,z)
                # Own U factor omits j exactly.
                assert f(1,q,z)==f(1,(q[0],(jp+1)%js)+y,z)
            assert val==sum(U0((aa*Bs+bp,jp)+y,z) for bp,jp in bks[c])
            memo[aa,c,y,z]=val;small_projection+=1
        for x in product(*(range(d) for d in dims)):
            i,j=x[:2];y=x[2:];aa=i//Bs;bb=i%Bs;c=hh[bb,j]
            Lval=sum(memo[aa,c,y,z]*f(0,x,z) for z in range(2))
            Eval=0
            for bp in sh[j]+(-1,):
                jp=look.get((c,bp))
                if jp is None or bp==bb or bp<0: small_invalid+=1;continue
                q=(aa*Bs+bp,jp)+y
                for z in range(2):
                    merged=f(1,q,z)*f(0,x,z)
                    # Change target row and reconstruct partner column, possibly dummy.
                    bb2=(bb+1)%Bs;x2=(aa*Bs+bb2,j)+y
                    jp2=look.get((hh[bb2,j],bp),0);q2=(aa*Bs+bp,jp2)+y
                    assert merged==f(1,q2,z)*f(0,x2,z);small_merge+=1
                    Eval+=merged*prod(f(p,q,z) for p in range(2,k))
            assert Lval-Eval==sum(prod(f(p,x,z) for p in range(k)) for z in range(2))
            small_coeff+=1

# Exact special parameters and deterministic-hash floor test.
special_budgets=rounded_budgets=0
for c0 in [F(1,6),F(1,6*10**6),F(1,6*10**24)]:
    for t0 in [c0/10**7,c0/10**10,c0/10**30]:
        beta=t0/2;rho=t0*c0/1000;alpha=rho/1000
        sig=F(21,20)*rho
        assert 5*beta*beta<rho/400 and alpha+sig<t0*c0/4
        assert alpha<rho/12
        special_budgets+=1
        # exact sufficient threshold L0, works even for tiny rational rates.
        X=F(800,1)/rho
        logceil=(X.numerator.bit_length()-X.denominator.bit_length())+6
        L0=(32*X*logceil).__ceil__()
        ell=L0.bit_length()+1
        assert rho*L0>=800*(4+ell)
        d=int(beta*L0);r0=int(rho*L0)
        assert 2*d>=beta*L0 and 2*r0>=rho*L0
        rounded_budgets+=1
for k in range(4,2000):
    r=k//2;s=(k+1)//2
    # certified logarithmic decrement via ratio and exact finite integer checks.
    if k%2==0: assert F(k+1,s+1)**2>2
    else: assert F(k+1,s+1)>=F(3,2)
    assert 20*r+40+3*r < F(4096*k,20)
assert 6**20<2**54
# Explicit giant rational retained exponent budget for small k via direct powers.
C0=4096
for k in range(4,9):
    r=k//2;s=(k+1)//2
    ak_den=(k+1)**(C0*k)
    as_den=(s+1)**(C0*s)
    cden=6*10**(6*(r-1))
    assert ak_den>=as_den**2 * cden *10**12 *r**3
print(json.dumps(dict(completion_checks=completion_checks,conditional_tree_checks=conditional_tree_checks,
    greedy_choices=greedy_choices,small_coeff=small_coeff,small_projection=small_projection,
    small_merge=small_merge,small_invalid=small_invalid,special_budgets=special_budgets,
    rounded_budgets=rounded_budgets,explicit_rate_checks=2000-4),sort_keys=True))
