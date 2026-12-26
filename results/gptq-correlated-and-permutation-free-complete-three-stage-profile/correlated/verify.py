#!/usr/bin/env python3
"""Finite exact algebraic controls; probability theorem is in README.md."""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
import json
import math
import random

rng=random.Random(2612261506)
counts=Counter()

def mat(rows):
    return tuple(tuple(F(x) for x in row) for row in rows)
def eye(n):
    return mat([[int(i==j) for j in range(n)] for i in range(n)])
def tr(A):
    return sum(A[i][i] for i in range(len(A)))
def T(A):
    return tuple(zip(*A))
@lru_cache(maxsize=20000)
def mm(A,B):
    return tuple(tuple(sum((x*y for x,y in zip(row,col)),F(0)) for col in T(B)) for row in A)
def add(A,B):
    return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(A,B))
def scale(c,A):
    return tuple(tuple(c*x for x in r) for r in A)
def center(A):
    z=tr(A)/len(A)
    return z,add(A,scale(-z,eye(len(A))))
def entry(A,v,w):
    return sum(v[i]*A[i][j]*w[j] for i in range(len(A)) for j in range(len(A)))
def col(A,i):
    return tuple(row[i] for row in A)
def mv(A,v):
    return tuple(sum(x*y for x,y in zip(row,v)) for row in A)
def outer(v,w):
    return tuple(tuple(x*y for y in w) for x in v)
def nrm2(A):
    return sum(x*x for row in A for x in row)
def diag(v):
    return mat([[v[i] if i==j else 0 for j in range(len(v))] for i in range(len(v))])
def power(A,d):
    B=eye(len(A))
    for _ in range(d):
        B=mm(B,A)
    return B
def sub(A,k):
    return tuple(tuple(row[:k]) for row in A[:k])
def det_inv(A):
    n=len(A)
    aug=[list(r)+list(e) for r,e in zip(A,eye(n))]
    det=F(1)
    for j in range(n):
        k=next((k for k in range(j,n) if aug[k][j]),None)
        assert k is not None
        if k!=j:
            aug[k],aug[j]=aug[j],aug[k];det=-det
        d=aug[j][j];det*=d
        aug[j]=[x/d for x in aug[j]]
        for k in range(n):
            if k!=j:
                z=aug[k][j]
                aug[k]=[x-z*y for x,y in zip(aug[k],aug[j])]
    B=tuple(tuple(row[n:]) for row in aug)
    assert mm(A,B)==eye(n)
    return det,B
@lru_cache(maxsize=None)
def partitions(n):
    if n==0:
        return ((),)
    if n==1:
        return ((0,),)
    return tuple(p+(i,) for p in partitions(n-1) for i in range(max(p)+2))
def rgs(vals):
    lab={}
    return tuple(lab.setdefault(x,len(lab)) for x in vals)
def even(p):
    return all(v%2==0 for v in Counter(p).values())
def mobius(p):
    return math.prod((-1)**(v-1)*math.factorial(v-1) for v in Counter(p).values())
def factors(Ms,idx):
    return math.prod(M[idx[2*j]][idx[2*j+1]] for j,M in enumerate(Ms))
def even_int_matrix(n):
    A=[[rng.randint(-4,4) for j in range(n)] for i in range(n)]
    A[-1][-1]=-sum(A[i][i] for i in range(n-1))
    return A

# Full shared signed permutation orbit over the genuine normalized Sylvester
# H_4/2. Store integer numerators so all averaging is exact.
n=4
H=tuple(tuple((-1)**((i&j).bit_count()) for j in range(n)) for i in range(n))
signed_perms=list(product(permutations(range(n)),product((-1,1),repeat=n)))
def conjugate_int(A,p,s):
    return tuple(tuple(s[i]*s[j]*A[p[i]][p[j]] for j in range(n)) for i in range(n))
rots=[conjugate_int(H,p,s) for p,s in signed_perms]
rot_mult=Counter(rots)
for R in rot_mult:
    assert tuple(tuple(sum(R[i][k]*R[j][k] for k in range(n)) for j in range(n)) for i in range(n))==tuple(tuple(n*int(i==j) for j in range(n)) for i in range(n))
    # Verify the actual orbit multiset is invariant under the signed-permutation generators.
    for j in range(n):
        s=[1]*n;s[j]=-1
        assert rot_mult[conjugate_int(R,list(range(n)),s)]==rot_mult[R]
        counts['orbit_sign_invariance']+=1
    for j in range(n-1):
        p=list(range(n));p[j],p[j+1]=p[j+1],p[j]
        assert rot_mult[conjugate_int(R,p,[1]*n)]==rot_mult[R]
        counts['orbit_permutation_invariance']+=1
counts['actual_shared_rotations']=len(rots)

# For traces T1=tr(R* A R B), T2=tr(R* C R E), the 8 deterministic
# index slots are a,b,c,d,e,f,g,h. The four R numerator factors are
# R[b,c] R[a,d] R[f,g] R[e,h]. Both traces share precisely the same R.
def coeff_num(idx):
    a,b,c,d,e,f,g,h=idx
    return sum(mult*R[b][c]*R[a][d]*R[f][g]*R[e][h] for R,mult in rot_mult.items())
coeff={}
for p in partitions(8):
    if max(p)>=n:continue
    q=coeff_num(p)
    coeff[p]=q
    if not even(p):
        assert q==0
        counts['odd_patterns_zero']+=1
    else:
        counts['even_coeff_patterns']+=1
    p2=[0,1,2,3]
    rng.shuffle(p2)
    assert coeff_num(tuple(p2[j] for j in p))==q
    counts['literal_coefficient_relabel']+=1
for case in range(10):
    Ms=[even_int_matrix(n) for _ in range(4)]
    mats=[mat(A) for A in Ms]
    via_patterns=0
    for p,q in coeff.items():
        if not q:continue
        s=sum(factors(Ms,tuple(labels[j] for j in p)) for labels in permutations(range(n),max(p)+1))
        via_patterns+=q*s
    actual=F(0)
    for R,mult in rot_mult.items():
        U=scale(F(1,2),mat(R))
        X=mm(mm(T(U),mats[0]),U)
        Y=mm(mm(T(U),mats[2]),U)
        val=tr(mm(X,mats[1]))*tr(mm(Y,mats[3]))
        actual+=mult*val
        counts['actual_disconnected_trace_products']+=1
    assert actual==F(via_patterns,16)
    counts['exact_coefficient_contractions']+=1

# Test the independent-label Moebius and counting Holder step. Even
# coarsening blocks with an isolated loop are the exact zero trace cases.
for m in range(2,6):
    for n0 in (2,3,4):
        patterns=[p for p in partitions(2*m) if even(p) and max(p)<n0]
        rng.shuffle(patterns)
        for p in patterns[:min(32,len(patterns))]:
            Ms=[even_int_matrix(n0) for _ in range(m)]
            assert all(sum(M[i][i] for i in range(n0))==0 for M in Ms)
            normsq=math.prod(sum(x*x for r in M for x in r) for M in Ms)
            B=max(p)+1
            lhs=sum(factors(Ms,tuple(labels[j] for j in p)) for labels in permutations(range(n0),B))
            rhs=0
            for z in partitions(B):
                rho=tuple(z[j] for j in p);r=max(rho)+1
                vals=[factors(Ms,tuple(labels[j] for j in rho)) for labels in product(range(n0),repeat=r)]
                total=sum(vals)
                isolated=any(rho[2*j]==rho[2*j+1] and rho.count(rho[2*j])==2 for j in range(m))
                if isolated:
                    assert total==0
                    counts['isolated_loop_trace_cancellations']+=1
                else:
                    assert sum(abs(v) for v in vals)**2<=normsq
                    counts['literal_holder_graph_checks']+=1
                rhs+=mobius(z)*total
                counts['partition_unrestricted_assignments']+=len(vals)
            assert lhs==rhs
            counts['exact_mobius_distinct_sums']+=1

@lru_cache(maxsize=None)
def ncparts(d):
    return tuple(p for p in partitions(d) if all(not(p[i]==p[k] and p[j]==p[l] and p[i]!=p[j]) for i,j,k,l in combinations(range(d),4)))
def free_moments(lams,t,D):
    mom=[F(1)]+[sum(x**d for x in lams)/len(lams) for d in range(1,D+1)]
    kap=[F(0)]*(D+1)
    out=[F(1)]
    for d in range(1,D+1):
        kap[d]=mom[d]-sum(math.prod(kap[v] for v in Counter(p).values()) for p in ncparts(d) if max(p)>0)
        out.append(sum(t**(d-max(p)-1)*math.prod(kap[v] for v in Counter(p).values()) for p in ncparts(d)))
    return out

# Direct literal centered-word compiler, producing alternating physical
# matrix factors. This independently tests the free scalar and the full
# exact power entry on non-coordinate projections.
def expand(seq):
    words={():F(1)}
    for typ,A in seq:
        mu,B=center(A);new={}
        def emit(key,coeff):
            if coeff:
                new[key]=new.get(key,F(0))+coeff
        for word,c in words.items():
            emit(word,c*mu)
            if any(x for row in B for x in row):
                if word and word[-1][0]==typ:
                    a,C=center(mm(word[-1][1],B))
                    emit(word[:-1],c*a)
                    if any(x for row in C for x in row):
                        emit(word[:-1]+((typ,C),),c)
                else:
                    emit(word+((typ,B),),c)
        words={w:c for w,c in new.items() if c}
    return words
def evalword(word,n):
    A=eye(n)
    for _,B in word:
        A=mm(A,B)
    return A

def householder(v):
    z=sum(x*x for x in v)
    return add(eye(len(v)),scale(-F(2,z),outer(v,v)))

n=4
lams=tuple(F(x,16) for x in (2,5,11,16))
O=householder((1,2,3,4))
J=householder((2,1,-1,2))
Sigma=mm(mm(J,diag(lams)),T(J))
assert mm(O,T(O))==eye(n)==mm(J,T(J))
for R in list(rot_mult)[:12]:
    U=scale(F(1,2),mat(R))
    X=mm(mm(T(U),Sigma),U)
    old=F(1)
    for k in range(1,n+1):
        Dk,Ik=det_inv(sub(X,k))
        assert F(1,Ik[-1][-1])==Dk/old
        old=Dk
        counts['actual_inverse_cholesky_pivots']+=1
for case,R in enumerate(list(rot_mult)[::max(1,len(rot_mult)//6)][:6]):
    U=scale(F(1,2),mat(R))
    X=mm(mm(T(U),Sigma),U)
    for k in range(1,n+1):
        P=mm(mm(O,diag([int(i<k) for i in range(n)])),T(O))
        assert mm(P,P)==P
        v=col(O,0);w=col(O,k-1)
        g=sum(x*y for x,y in zip(v,w))
        E=add(outer(w,v),scale(-g/n,eye(n)))
        assert tr(E)==0 and nrm2(E)<=1
        assert mv(P,v)==v and mv(P,w)==w
        assert entry(X,v,w)-g*tr(X)/n==tr(mm(X,E))
        counts['literal_low_frobenius_probe']+=1
        expected=free_moments(lams,F(k,n),5)
        for d in range(1,6):
            seq=[]
            for j in range(d):
                if j:seq.append((1,P))
                seq.append((0,X))
            words=expand(seq)
            value=F(0);scalar=F(0);reduced_value=F(0)
            for word,c in words.items():
                assert all(tr(B)==0 for _,B in word)
                assert all(word[i][0]!=word[i+1][0] for i in range(len(word)-1))
                val=c*entry(evalword(word,n),v,w)
                value+=val
                weight=c;trim=word
                while trim and trim[0][0]==1:
                    B=trim[0][1];b=entry(B,v,v);assert mv(B,v)==tuple(b*x for x in v)
                    weight*=b;trim=trim[1:]
                while trim and trim[-1][0]==1:
                    B=trim[-1][1];b=entry(B,w,w);assert mv(B,w)==tuple(b*x for x in w)
                    weight*=b;trim=trim[:-1]
                if not trim:
                    scalar+=weight
                else:
                    assert trim[0][0]==0==trim[-1][0]
                rv=weight*entry(evalword(trim,n),v,w)
                assert rv==val
                reduced_value+=rv
                counts['literal_centered_word_terms']+=1
            assert value==reduced_value==entry(power(mm(mm(P,X),P),d),v,w)
            assert scalar==expected[d]
            counts['actual_projection_power_reductions']+=1
            counts['independent_free_compression_moments']+=1

# Exact rational Chebyshev polynomial recurrence and scalar residual.
def pa(a,b):
    return tuple((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))))
def ps(c,a):
    return tuple(c*x for x in a)
def pm(a,b):
    out=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j]+=x*y
    return tuple(out)
def pe(a,x):
    val=F(0)
    for c in reversed(a):val=val*x+c
    return val
for a in (F(1,4096),F(1,64),F(1,16),F(1,4),F(1,2)):
    linear=((1+a)/(1-a),-2/(1-a))
    Tm=(F(1),);Tc=linear
    for d in range(1,17):
        assert Tc[0]>=1
        assert sum(abs(x) for x in Tc)<=15**d
        Q=ps(1/Tc[0],Tc)
        P=tuple(-x for x in Q[1:])
        assert Q[0]==1 and sum(abs(x) for x in P)<=1+15**d
        for i in range(65):
            x=a+(1-a)*F(i,64)
            assert abs(pe(Tc,x))<=1
            assert 1-x*pe(P,x)==pe(Q,x)
            assert abs(1/x-pe(P,x))<=1/(x*Tc[0])
            counts['rational_chebyshev_residuals']+=1
        Tm,Tc=Tc,pa(ps(2,pm(linear,Tc)),ps(-1,Tm))
        counts['chebyshev_coefficient_bounds']+=1

print(json.dumps(dict(sorted(counts.items())),sort_keys=True,indent=2))
