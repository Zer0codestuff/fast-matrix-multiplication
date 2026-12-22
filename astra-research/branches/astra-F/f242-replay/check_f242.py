#!/usr/bin/env python3
from fractions import Fraction as Q
from itertools import product
from random import Random
import json
from hashlib import sha256
def trim(a):
    a=list(a)
    while len(a)>1 and a[-1]==0:a.pop()
    return a
def pell(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):c[i+j]+=x*y
    return trim(c)
def plus(a,b,t=Q(1)):
    c=[Q(0)]*max(len(a),len(b))
    for i,x in enumerate(a):c[i]+=x
    for i,y in enumerate(b):c[i]+=t*y
    return trim(c)
def dive(a,b):
    a=trim(a);b=trim(b)
    if len(a)<len(b):return [Q(0)],a
    c=[Q(0)]*(len(a)-len(b)+1)
    for k in reversed(range(len(c))):
        c[k]=a[k+len(b)-1]/b[-1]
        for j,y in enumerate(b):a[k+j]-=c[k]*y
    return trim(c),trim(a)
def val(a,x):
    r=0
    for y in reversed(a):r=y+r*x
    return r
def prod_tags(tags):
    f=[Q(1)]
    for a in tags:f=pell(f,[-a,1])
    return f
def mm(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def tr(A):return list(map(list,zip(*A)))
def ident(n):return [[Q(i==j) for j in range(n)] for i in range(n)]
def mod(x,p):return x.numerator*pow(x.denominator,-1,p)%p
def mm_p(A,B,p):return [[sum(x*y for x,y in zip(a,b))%p for b in zip(*B)] for a in A]
def rankp(A,p):
    A=[list(a) for a in A];l=0
    for j in range(len(A[0])):
        idx=next((i for i in range(l,len(A)) if A[i][j]),None)
        if idx is None:continue
        A[l],A[idx]=A[idx],A[l];u=pow(A[l][j],-1,p)
        A[l]=[x*u%p for x in A[l]]
        for k in range(l+1,len(A)):
            c=A[k][j]
            if c:A[k]=[(x-c*y)%p for x,y in zip(A[k],A[l])]
        l+=1
    return l
def cpoly(A):
    # Independent trace recursion over Q; no interpolation identity used.
    n=len(A);B=ident(n);coeff=[Q(1)]
    for k in range(1,n+1):
        C=mm(A,B);c=-sum(C[j][j] for j in range(n))/k
        for j in range(n):C[j][j]+=c
        coeff.append(c);B=C
    assert all(not x for a in B for x in a)
    return list(reversed(coeff))
def mod_cyclic(A,p):
    n=len(A)
    W=[[mod(x,p) for x in a] for a in A]
    B=[[int(i==j) for j in range(n)] for i in range(n)]
    powers=[]
    for _ in range(n):
        powers.append([x for a in B for x in a]);B=mm_p(B,W,p)
    return rankp(powers,p)==n
def cyclic_vec(A,p):
    n=len(A)
    W=[[mod(x,p) for x in a] for a in A]
    for v in product(range(p),repeat=n):
        if not any(v):continue
        x=[[a] for a in v];P=[]
        for _ in range(n):P.append([a[0] for a in x]);x=mm_p(W,x,p)
        if rankp(P,p)==n:return [Q(a) for a in v]
    raise AssertionError
def companion(f):
    n=len(f)-1;C=[[Q(0)]*n for _ in range(n)]
    for j in range(n-1):C[j+1][j]=1
    for i in range(n):C[i][-1]=-f[i]
    return C
def emit(f,p,full=False):
    f=list(map(Q,f));n=len(f)-1
    roots=[a for a in range(p) if mod(val(f,a),p)==0]
    t=len(roots);s=(n-t+p-1)//p
    if not s:
        assert len(roots)==n
        return s,0,False,0
    if n<=p*s:
        C=companion(f);nxt=0
        Dsplit=[[Q(0)]*n for _ in range(n)]
        out=[]
        for a in range(s):
            size=min(p,n-nxt);tags=list(range(size))
            Z=companion(prod_tags(tags))
            W=[[Q(t)**j for j in range(size)] for t in tags]
            assert rankp([[mod(x,p) for x in row] for row in W],p)==size
            assert mm(W,Z)==[[t*x for x in row] for t,row in zip(tags,W)]
            for i in range(size):
                for j in range(size):Dsplit[nxt+i][nxt+j]=Z[i][j]
            out.append(nxt+size-1);nxt+=size
        assert nxt==n and len(out)==s
        assert all(C[i][j]==Dsplit[i][j] for i in range(n) for j in range(n) if j not in out)
        assert mod_cyclic(C,p)
        return s,0,False,0
    last=n-p*(s-1);u=max(0,last-p)
    sets=[list(range(p)) for _ in range(s-1)]+[(list(range(last)) if last<=p else list(range(p))+[p+x for x in roots[:u]])]
    d=prod_tags(roots[:u]);q,remainder=dive(f,d)
    assert all(mod(x,p)==0 for x in remainder)
    H=[[[Q(0)] for _ in range(s)] for _ in range(s)]
    for a in range(s-1):
        H[a][a]=[Q(0)]*p+[Q(1)];H[a+1][a]=[Q(-1)]
    for a in range(s):
        block=q[p*a:(p*(a+1) if a+1<s else None)]
        H[a][-1]=pell(d,block or [Q(0)])
        if not a:H[a][-1]=plus(H[a][-1],remainder)
    flat=[z for block in sets for z in block]
    U=[[Q(0)]*s for _ in range(n)];V=[[Q(0)]*n for _ in range(s)]
    j=0;zero_k=0
    for a,tags in enumerate(sets):
        g=prod_tags(tags)
        for tag in tags:
            diff=val([i*x for i,x in enumerate(g) if i],tag)
            ws=[val(H[b][a],tag)/diff for b in range(s)]
            assert all(x.denominator%p for x in ws)
            if a==s-1 and tag in roots[:u]:
                assert not any(ws[1:])
                U[j][a]=ws[0];V[0][j]=Q(1)
                zero_k+=int(not ws[0])
            else:
                U[j][a]=Q(1)
                for b in range(s):V[b][j]=ws[b]
            j+=1
    UV=mm(U,V)
    M=[[Q(flat[i] if i==j else 0)-UV[i][j] for j in range(n)] for i in range(n)]
    assert cpoly(M)==f, (p,f,s,u,cpoly(M),H,sets,U,V)
    assert mod_cyclic(M,p)
    if full:
        C=companion(f);v=cyclic_vec(M,p);Mvec=[[x] for x in v];X=[]
        for j in range(n):
            X.append([a[0] for a in Mvec]);Mvec=mm(M,Mvec)
        P=tr(X)
        assert mm(M,P)==mm(P,C)
        dd=[[Q(flat[i] if i==j else 0) for j in range(n)] for i in range(n)]
        assert mm(P,C)==[[u-v for u,v in zip(a,b)] for a,b in zip(mm(dd,P),mm(U,mm(V,P)))]
        for k in [1,2,7,31]:
            pk=p**k
            assert [[mod(x,pk) for x in a] for a in mm(M,P)]==[[mod(x,pk) for x in a] for a in mm(P,C)]
    return s,u,bool(any(remainder)),zero_k
def enumerate_small():
    rng=Random(6014082);cases=[]
    for p,K in [(2,8),(3,6),(5,4)]:
        row={'p':p,'top_degree':K,'polynomials':0,'rational_tapes':0,'double_projective_cases':0,'nonzero_remainders':0,'zero_tag_weight_count':0,'max_excess':0}
        for n in range(1,K+1):
            for coeff in product(range(p),repeat=n):
                f=[a+p*rng.randrange(-2,3) for a in coeff]+[1]
                s,u,R,z=emit(f,p)
                row['polynomials']+=1
                row['rational_tapes']+=bool(s)
                row['double_projective_cases']+=bool(u)
                row['nonzero_remainders']+=R
                row['zero_tag_weight_count']+=z
                row['max_excess']=max(row['max_excess'],s)
        cases.append(row)
    return cases
exact=[]
for p,blocks,delta in [(2,[(0,4),(1,4)],2),(2,[(0,4),(1,4)],0),(3,[(0,6),(1,5)],3),(5,[(0,3),(1,2),(2,3)],5),(2,[(0,4),(1,4)],2**1024)]:
    f=prod_tags([x for x,c in blocks for _ in range(c)])
    f[0]+=delta
    s,u,R,z=emit(f,p,True)
    exact.append(dict(p=p,n=len(f)-1,rank=(len(f)-1)+s,doubled_tags=u,remainder_nonzero=R,zero_tag_weights=z,large_coefficient_bits=delta.bit_length()))
print(json.dumps(dict(status='PASS',full_tape_fixtures=exact,exhaustive_monic_residue_polynomial_families=enumerate_small()),indent=2))
