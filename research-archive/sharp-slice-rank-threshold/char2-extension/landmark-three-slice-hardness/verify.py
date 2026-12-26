#!/usr/bin/env python3
"""Exact finite checks, actual binary cells/tapes; standard library."""
import random, json, itertools
from collections import deque
rng=random.Random(628277)

def rank(rows):
    p={}
    for x in rows:
        while x:
            i=x.bit_length()-1
            if i in p:x^=p[i]
            else:p[i]=x;break
    return len(p)

def ident(n):return [1<<i for i in range(n)]
def add(A,B):return [a^b for a,b in zip(A,B)]
def tr(A,n):return [sum(((a>>j)&1)<<i for i,a in enumerate(A)) for j in range(n)]
def mul(A,B):
    C=[]
    for a in A:
        z=0
        while a:
            b=a&-a;z^=B[b.bit_length()-1];a^=b
        C.append(z)
    return C
def inv(A):
    n=len(A);M=[a|(1<<(n+i)) for i,a in enumerate(A)]
    for i in range(n):
        p=next((j for j in range(i,n) if (M[j]>>i)&1),None)
        if p is None:return None
        M[i],M[p]=M[p],M[i]
        for j in range(n):
            if j!=i and ((M[j]>>i)&1):M[j]^=M[i]
    return [a>>n for a in M]
def bdiag(A,B):return A+[a<<len(A) for a in B]
def matcols(cols,n):return tr(cols,n)
def subspace_basis(vectors):
    out=[]
    for v in vectors:
        if rank(out+[v])>len(out):out.append(v)
    return out
def span(B):
    S=[0]
    for b in B:S += [x^b for x in S]
    return frozenset(S)
def rankfactor(A):
    n=len(A);cs=tr(A,n);cols=subspace_basis(cs);k=len(cols)
    # Select independent rows of the full n-by-k column matrix.
    U=matcols(cols,n);rr=[];R=[]
    for i,a in enumerate(U):
        if rank(R+[a])>len(R):R.append(a);rr.append(i)
        if len(R)==k:break
    Vi=inv(R) if k else []
    rows=mul(Vi,[A[i] for i in rr])
    assert mul(U,rows)==A
    return cols,rows

# All rank-2 projections of F2^4, from actual image+kernel subspaces.
subspaces={span([a,b]) for a in range(1,16) for b in range(a+1,16)}
subspaces=[s for s in subspaces if len(s)==4]
projections=[]
for U in subspaces:
    us=subspace_basis(sorted(U))
    for W in subspaces:
        if U&W!={0}:continue
        ws=subspace_basis(sorted(W));P=matcols(us+ws,4);Pi=inv(P);assert Pi
        Z=mul(P,[Pi[0],Pi[1],0,0]);assert mul(Z,Z)==Z
        projections.append((Z,U,W))
assert len(projections)==560

def parts(M):
    # Every additive-in-rank subset of any rank-two factorization.
    cols,rows=rankfactor(M);assert len(cols)==2
    out={tuple([0]*4),tuple(M)}
    for a in range(1,4):
        for b in range(1,4):
            if a==b:continue
            G=[a,b];Gi=inv(G)
            U=mul(matcols(cols,4),G);V=mul(Gi,rows)
            uc=tr(U,2)
            for x,y in zip(uc,V):
                out.add(tuple(y if (x>>i)&1 else 0 for i in range(4)))
    return list(out)

# For fixed pencil, independently try every rank-additive group splitting,
# including all THIRD=1 Y terms (not enforcing the new lemma).
def small_check():
    I=ident(4);checks=pos=neg=partialtrials=0;tries=0
    while checks<160:
        tries+=1;B=[rng.randrange(16) for _ in range(4)]
        if inv(B) is None or inv(add(B,I)) is None:continue
        C,U0,W0=rng.choice(projections)
        if inv(add(B,C)) is None or inv(add(add(B,C),I)) is None:continue
        T=add(inv(B),I)
        direct=False;equiv=False
        for Z,U,W in projections:
            X=add(I,Z);Y=add(B,Z)
            if rank(Y)!=2:continue
            # Direct all rank-two aggregate subsets including Y.
            px,py,pz=parts(X),parts(Y),parts(Z)
            for x in px:
                for y in py:
                    partialtrials+=len(pz)
                    if tuple(add(add(C,x),y)) in pz:direct=True
            # Independent set-level invariant complement test.
            # Apply column operator to packed vector.
            def apply(A,x):return sum(((a&x).bit_count()%2)<<i for i,a in enumerate(A))
            if frozenset(apply(T,u) for u in U)==W and all(apply(C,u) in U for u in U) and all(apply(C,w) in W for w in W):equiv=True
        assert direct==equiv
        checks+=1;pos+=direct;neg+=not direct
    return dict(fixtures=checks,yes=pos,no=neg,partial_split_candidates=partialtrials,draws=tries)

# GF(2^r) arithmetic packed polynomial representation.
def mod(a,f):
    while a.bit_length()>=f.bit_length():a^=f<<(a.bit_length()-f.bit_length())
    return a
def pmul(a,b,f):
    z=0
    while b:
        if b&1:z^=a
        b>>=1;a<<=1
        if a.bit_length()==f.bit_length():a^=f
    return z
def power(a,n,f):
    b=1
    while n:
        if n&1:b=pmul(a,b,f)
        a=pmul(a,a,f);n>>=1
    return b
def gcd(a,b):
    while b:a,b=b,mod(a,b)
    return a
def irr(f,d):
    x=2
    for i in range(1,d+1):
        x=pmul(x,x,f)
        if i<=d//2 and gcd(x^2,f)!=1:return False
    return x==2
# Small field for exact fixtures; not the theorem's conservative field bound.
degree=12;q=8
f=next((1<<degree)|a for a in range(1,1<<degree,2) if irr((1<<degree)|a,degree))
K=1<<degree
def fm(a,b):return pmul(a,b,f)
def fp(a,p):return power(a,p,f)
def full_orbit(a):
    S=[];x=a
    while x not in S:S.append(x);x=fm(x,x)
    return frozenset(S)
E=[a for a in range(K) if fp(a,q)==a]
eb=subspace_basis(E);assert len(E)==8 and len(eb)==3
# basis of K over E, and matching binary physical coordinates
kb=[];bas=[]
for a in range(1,K):
    v=[fm(a,e) for e in eb]
    if rank(bas+v)>len(bas):kb.append(a);bas+=v
    if len(kb)==4:break
assert len(bas)==degree and rank(bas)==degree
encode={}
for x in range(K):
    b=0
    for i,a in enumerate(bas):
        if x>>i&1:b^=a
    encode[b]=x
assert len(encode)==K
eco={}
for x in range(q):
    z=0
    for i,a in enumerate(eb):
        if x>>i&1:z^=a
    eco[z]=x
def kmat(theta):return matcols([encode[fm(theta,b)] for b in bas],degree)
def emat(a):return matcols([eco[fm(a,b)] for b in eb],3)
alpha=next(a for a in E[1:] if 1^a^fm(a,a))

# Build cells independently by explicit group descriptions.
def fixture(clauses):
    pairs=[];occ=[];byvar={}
    for c in clauses:
        o=[]
        for v in c:
            p=len(pairs);pairs.append(v);o.append(p);byvar.setdefault(v,[]).append(p)
        occ.append(o)
    aux=[]
    for c in clauses:
        z=[]
        for _ in c:z.append(len(pairs));pairs.append('aux')
        aux.append(z)
    P=len(pairs);N=2*P;n=4*N;d=3*n
    count=[0]*N;blocks=[]
    def cell(p,t):
        j=2*p+t
        a=4*j+count[j];count[j]+=1;assert count[j]<=4
        return a
    def swap(p,t,pp,tt):blocks.append(([cell(p,t),cell(pp,tt)],[[0,1],[1,0]]))
    for p in range(P):swap(p,0,p,1)
    for ps in byvar.values():
        for p,pp in zip(ps,ps[1:]):swap(p,1,pp,0);swap(p,0,pp,1)
    xs=E[:3];Sc=[[0]*6 for _ in range(6)]
    for i in range(3):
        Sc[i][i]=Sc[i+3][i+3]=1
        for j in range(3):Sc[i][j+3]=xs[i]^xs[j];Sc[i+3][j]=1
    for o,a in zip(occ,aux):
        blocks.append(([cell(p,1) for p in o+a],Sc))
        blocks.append(([cell(p,0) for p in o+a],[list(r) for r in zip(*Sc)]))
    for p in range(P):
        while count[2*p]<4:swap(p,0,p,1)
    assert count==[4]*N
    S=[0]*d
    for cells,M in blocks:
        for i,ri in enumerate(cells):
            for j,rj in enumerate(cells):
                m=emat(fm(alpha,M[i][j]))
                for a in range(3):S[3*ri+a]|=m[a]<<(3*rj)
    assert inv(S)
    # Check literal binary rank across block complements for EVERY exact-one-per-pair assignment.
    # Blocks are independent; cache all local submasks once.
    tab=[]
    for cells,M in blocks:
        h=len(cells);good={}
        bm=[[emat(a) for a in row] for row in M]
        for mask in range(1<<h):
            if mask.bit_count()*2!=h:good[mask]=False;continue
            iis=[i for i in range(h) if not(mask>>i&1)];jjs=[j for j in range(h) if mask>>j&1]
            A=[]
            for i in iis:
                for a in range(3):A.append(sum(bm[i][j][a]<<(3*b) for b,j in enumerate(jjs)))
            good[mask]=rank(A)==3*len(jjs)
        tab.append(good)
    truth_solutions=[]
    for bits in itertools.product(range(2),repeat=len(byvar)):
        assign=dict(zip(byvar,bits))
        if all(sum(assign[v] for v in c)==1 for c in clauses):truth_solutions.append(assign)
    complements=[]
    for mask in range(1<<P):
        good=True
        for (cells,_),tb in zip(blocks,tab):
            m=0
            for i,cellno in enumerate(cells):
                module=cellno//4;p=module//2;t=module%2
                if (mask>>p&1)==t:m|=1<<i
            if not tb[m]:good=False;break
        if good:complements.append(mask)
    assert bool(complements)==bool(truth_solutions)
    # Greedy full-degree values, actual determinant for each provisional module assignment.
    theta=[0]*N;used=set();tries=0
    I0=ident(d);C=I0+[0]*d;I=ident(2*d)
    RS=[0]*d
    # R basis is blockwise 12 bits; D0 uses two copies of V0.
    def Tmat():
        R=[]
        for j,z in enumerate(theta):R += [a<<(degree*j) for a in kmat(z)]
        SR=mul(S,R);SRp=add(S,SR)
        return [a|(s<<d) for a,s in zip(SR,S)]+[a|(s<<d) for a,s in zip(SRp,S)],R
    T0,_=Tmat();assert inv(add(I,T0))
    # Independent fixed-seed greedy candidate order from field elements.
    for j in range(N):
        while True:
            a=rng.randrange(K);orb=full_orbit(a)
            if len(orb)!=degree or orb in used:continue
            tries+=1;theta[j]=a
            T,R=Tmat()
            if inv(add(I,T)) is not None:used.add(orb);break
            theta[j]=0
    T,R=Tmat();B=inv(add(I,T));assert B and inv(T) and inv(B) and inv(add(I,B))
    assert inv(add(B,C)) and inv(add(add(I,B),C))
    Q=mul(mul(inv(T),C),T)
    QQ=[a|(b<<d) for a,b in zip(R,I0)]+[a|(b<<d) for a,b in zip(mul(R,add(R,I0)),add(R,I0))]
    assert Q==QQ and mul(Q,Q)==Q
    cc=add(I,C);central=add(mul(mul(C,Q),C),mul(mul(cc,add(I,Q)),cc))
    assert central==bdiag(R,R)
    tape_atoms=0;coeffs=0
    if complements:
        # Literal selected module subspaces, actual complement and exact term tape.
        mask=complements[0]
        js=[j for j in range(N) if (mask>>(j//2)&1)==j%2]
        uc0=[1<<(degree*j+a) for j in js for a in range(degree)]
        W0=mul(S,matcols(uc0,d));wc0=tr(W0,len(uc0))
        U=uc0+[u<<d for u in uc0];W=wc0+[w<<d for w in wc0]
        k=d;assert len(U)==len(W)==k
        Pmat=matcols(U+W,2*d);Pi=inv(Pmat);assert Pi
        atoms=[]
        for j,u in enumerate(U):atoms.append((3+(4 if j<len(uc0) else 0),u,Pi[j]))
        for j,w in enumerate(W):atoms.append((1+(4 if j<len(wc0) else 0),w,Pi[k+j]))
        Z=mul(Pmat,Pi[:k]+[0]*k);Y=add(B,Z)
        yc,yr=rankfactor(Y);assert len(yc)==k
        for u,v in zip(yc,yr):atoms.append((2,u,v))
        assert len(atoms)==3*k
        # Literal complete 3*L*L coefficient equality using row-packed XOR.
        out=[[0]*(2*d) for _ in range(3)]
        for a,u,v in atoms:
            assert a and u and v
            for i in range(2*d):
                if (u>>i)&1:
                    for s in range(3):
                        if (a>>s)&1:out[s][i]^=v
        assert out==[I,B,C]
        tape_atoms=len(atoms);coeffs=3*(2*d)**2
    # For no fixtures, the exhaustive module assignment search above is exact
    # after the analytic rigidity, not brute force over arbitrary CP tapes.
    return dict(clauses=len(clauses),variables=len(byvar),modules=N,binary_size=2*d,
                truth_solutions=len(truth_solutions),module_complements=len(complements),
                pair_choices=1<<P,greedy_trials=tries,atoms=tape_atoms,tensor_cells=coeffs)

if __name__=='__main__':
    sc=small_check()
    instances=[
      [('a','b','c')], [('a','a','a')], [('a','a','b')],
      [('a','b','c'),('a','d','e')], [('a','a','b'),('a','b','b')],
      [('a','b','c'),('a','b','d')], [('a','a','a'),('b','c','d')],
      [('a','b','c'),('a','b','c')],
    ]
    rec=[fixture(c) for c in instances]
    print(json.dumps(dict(field=dict(q=q,degree=degree,modulus=f),small=sc,
                          fixtures=rec,summary={k:sum(a[k] for a in rec) for k in ['pair_choices','greedy_trials','atoms','tensor_cells']}),indent=2,sort_keys=True))
