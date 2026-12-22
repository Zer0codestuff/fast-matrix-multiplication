#!/usr/bin/env python3
from pathlib import Path
src=Path(__file__).parent.parent/'f237-replay'/'check_f237.py'
prefix=src.read_text().split('def one(')[0]
exec(compile(prefix,str(src),'exec'))
def stacked(A,p):
    pivot=unitrows(A,p);n=len(A);B=inv(rows(A,pivot));out=[]
    for j in range(n):
        if j in pivot:continue
        row=[Q(i==j) for i in range(n)]
        for idx,c in zip(pivot,mul([A[j]],B)[0]):row[idx]-=c
        out.append(row)
    assert all(v==0 for a in mul(out,A) for v in a)
    return out
def one(n,s,m,p,seed):
    r=n+s;rng=Random(seed); tries=0
    assert 3*s>n and (m-1)*(n-2*s)>=n-s
    while True:
        tries+=1;G=I(r)
        for _ in range(5*r):
            a,b=rng.sample(range(r),2);S=I(r);S[a][b]=Q(rng.choice([-2,-1,1,2]))
            G=mul(G,S)
        GI=inv(G)
        lam=[[rng.randrange(p) for _ in range(r)] for _ in range(m)]
        Z=[mul(mul(GI,diag(v)),G) for v in lam]
        N=[block(z,n,s)[0] for z in Z]
        K={(i,j):kapp(N[i],N[j]) for i,j in combinations(range(m),2)}
        J={ab:im(v,p) for ab,v in K.items()}
        if not all(len(a[0])==2*s for a in J.values()):continue
        F={ab:stacked(v,p) for ab,v in J.items()}
        U=[sum([F[tuple(sorted((i,j)))] for j in range(m) if j!=i],[]) for i in range(m)]
        if all(rank(a,p)==n-s for a in U):break
    S=[ker(a,p) for a in U]
    assert all(len(q[0])==s for q in S)
    assert all(rank(cat(J[i],J[j]),p)<3*s for i,j in combinations(J,2))
    def split(i,j):
        P=lsolve(cat(S[i],S[j]),K[(i,j)],p)
        return P[:s],P[s:]
    a01,b01=split(0,1);a02,b02=split(0,2);a12,b12=split(1,2)
    X,Y,D=[[None]*m for _ in range(3)]
    X[0]=S[0];Y[1]=neg(a01)
    X[2]=rsolve(mul(S[2],b12),Y[1],p)
    Y[0]=lsolve(X[2],mul(S[2],b02),p);Y[2]=neg(a02)
    X[1]=rsolve(neg(mul(S[1],a12)),Y[2],p)
    DD=lsolve(cat(X[2],neg(X[1])),sub(mul(N[1],X[2]),mul(N[2],X[1])),p)
    D[1],D[2]=DD[:s],DD[s:]
    D[0]=lsolve(X[1],add(sub(mul(N[0],X[1]),mul(N[1],X[0])),mul(X[0],D[1])),p)
    for i in range(3,m):
        u,v=split(0,i);Y[i]=neg(u);X[i]=rsolve(mul(S[i],v),Y[0],p)
        D[i]=lsolve(X[0],sub(mul(X[i],D[0]),sub(mul(N[0],X[i]),mul(N[i],X[0]))),p)
    Zstar=[pack(*b) for b in zip(N,X,Y,D)]
    assert all(not any(v for a in kapp(z,w) for v in a) for z,w in combinations(Zstar,2))
    gam=lsolve(block(Z[0],n,s)[1],X[0],p)
    GG=cat(I(n),[[Q(0)]*s for _ in range(n)])+cat([[Q(0)]*n for _ in range(s)],gam)
    assert all(mul(mul(inv(GG),z),GG)==q for z,q in zip(Z,Zstar))
    return dict(p=p,n=n,s=s,normalized_nonreference_slices=m,rank=r,seed=seed,construction_trials=tries,pair_rank=2*s,stacked_annihilator_ranks=[rank(a,p) for a in U],triple_sum_requirement_possible=False,exact_rebuilt_coefficients=m*r*r,exact_checked_commutator_coefficients=m*(m-1)//2*r*r,max_coefficient_bits=max(max(abs(v.numerator).bit_length(),v.denominator.bit_length()) for A in Zstar for a in A for v in a))
print(json.dumps(dict(status='PASS',fixtures=[one(5,2,4,11,454),one(7,3,5,13,456)]),indent=2))
