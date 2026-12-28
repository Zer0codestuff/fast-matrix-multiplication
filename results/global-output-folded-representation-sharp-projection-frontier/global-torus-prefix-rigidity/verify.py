from itertools import product
from fractions import Fraction as F
from random import Random
import json
rng=Random(519937)
cnt={}
def bump(k,n=1):cnt[k]=cnt.get(k,0)+n
def zero(h,w=None):return [[0]*(w if w is not None else h)for _ in range(h)]
def mat(h,w,p):return [[rng.randrange(p) for _ in range(w)] for _ in range(h)]
def E(d,i,j):A=zero(d);A[i][j]=1;return A
def tr(A):return list(map(list,zip(*A)))
def mm(A,B,p):
    return [[sum(x*y for x,y in zip(r,c))%p for c in zip(*B)]for r in A]
def add(A,B,p):return [[(x+y)%p for x,y in zip(r,s)] for r,s in zip(A,B)]
def idm(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def rr(A,p):
    A=[list(map(lambda x:x%p,r))for r in A];h=0;piv=[]
    for j in range(len(A[0]) if A else 0):
        i=next((i for i in range(h,len(A)) if A[i][j]),None)
        if i is None:continue
        A[i],A[h]=A[h],A[i]
        t=pow(A[h][j],-1,p);A[h]=[x*t%p for x in A[h]]
        for k in range(len(A)):
            if k!=h:
                t=A[k][j];A[k]=[(x-t*y)%p for x,y in zip(A[k],A[h])]
        piv.append(j);h+=1
        if h==len(A):break
    return A[:h],piv
def rank(A,p):return len(rr(A,p)[1])
def null(A,n,p):
    R,piv=rr(A,p)
    free=[j for j in range(n)if j not in piv]
    out=[]
    for j in free:
        x=[0]*n;x[j]=1
        for row,k in zip(R,piv):x[k]=-row[j]%p
        out.append(x)
    return out
def hcat(Ls,D):
    return [sum((L[o]for L in Ls),[])for o in range(D)]
def decoder_info(L,d,p):
    D=len(L);qs=rank(L,p)
    mats=[[r[i*d:(i+1)*d]for i in range(d)]for r in L]
    r=rank([col for M in mats for col in tr(M)],p)
    s=rank([row for M in mats for row in M],p)
    assert qs<=r*s<=F(d*(r+s),2)
    return qs,r,s
def pivot_counts(ds,Ls,p):
    D=len(Ls[0]);L=hcat(Ls,D)
    R,piv=rr(L,p);ps=[];off=0;ws=[]
    for d in ds:
        ps.append(sum(off<=j<off+d*d for j in piv))
        ws.extend((off+d*i,k)for i,k in product(range(d),repeat=2))
        off+=d*d
    assert sum(ps)==rank(L,p)
    for k in range(1,len(ds)+1):
        assert sum(ps[:k])==rank(hcat(Ls[:k],D),p)
        bump('exact_global_prefix_ranks')
    for s,k in enumerate(piv):
        assert R[s][k]==1 and all(x==0 for x in R[s][:k])
        for j,x in enumerate(R[s]):
            if x:
                a,b=ws[j];assert a+b==j
                for t in range(1,min(p,4)):
                    y=x*pow(t,a,p)*pow(t,b,p)*pow(pow(t,k,p),-1,p)%p
                    assert y==x*pow(t,j-k,p)%p
                    bump('literal_global_torus_coefficients')
    return ps
# Build actual folded tensor flattenings to verify opposite-bank disjointness.
def source_flat(ds,Ls,p):
    n=sum(d*d for d in ds);D=len(Ls[0]);A=zero(n,n*D);B=zero(n,n*D)
    off=0;sumr=sums=0
    for d,L in zip(ds,Ls):
        q,r,s=decoder_info(L,d,p);sumr+=d*r;sums+=d*s
        for i,j,k,o in product(range(d),range(d),range(d),range(D)):
            x=off+i*d+j;y=off+j*d+k;z=L[o][i*d+k]
            A[x][y*D+o]=z;B[y][x*D+o]=z
        off+=d*d
    assert rank(A,p)==sumr and rank(B,p)==sums
    bump('actual_folded_source_flattens');bump('folded_source_flatten_entries',2*n*n*D)
# Actual target reshuffle from arbitrary block encoders.
def resh(a,b,c,U,W,X,L,p):
    d=len(U[0]);D=a*c;inds=list(product(range(a),range(c),range(b)));H=[]
    BX={(j,k):mm(W[j],X[k],p)for j,k in product(range(b),range(c))}
    for i,k,j in inds:
        row=[]
        for i0,k0,j0 in inds:
            M=mm(U[i*b+j],BX[j0,k],p)
            row.append(sum(M[s][t]*L[i0*c+k0][s*d+t]for s,t in product(range(d),repeat=2))%p)
        H.append(row)
    q=rank(L,p);assert rank(H,p)<=q*min(b,d*d)
    bump('actual_block_reshuffles');bump('actual_block_reshuffle_entries',len(inds)**2)
    return H
def outquot(H,D,b,K,p):
    # H columns are (outer output o, inner j'); K rows are quotient covectors.
    return [[sum(row[o*b+j]*u[o]for o in range(D))%p for u in K for j in range(b)]for row in H]
def verify_family(a,b,c,blocks,p,exact=False):
    blocks=sorted(blocks,key=lambda x:-len(x[0][0]))
    ds=[len(x[0][0])for x in blocks];Ls=[x[-1]for x in blocks];D=a*c
    ps=pivot_counts(ds,Ls,p)
    infos=[decoder_info(L,d,p) for d,L in zip(ds,Ls)]
    fs=[F(d*(r+s),2)for d,(q,r,s)in zip(ds,infos)]
    Hs=[resh(a,b,c,*z,p)for z in blocks]
    H=zero(D*b)
    for h in Hs:H=add(H,h,p)
    if exact:assert H==idm(D*b) and sum(ps)==D
    for t in sorted(set(ds)|{max(ds)+1}):
        nh=sum(d>=t for d in ds)
        cols=hcat(Ls[:nh],D)if nh else [[]for _ in range(D)]
        h=rank(cols,p);assert h==sum(ps[:nh])
        K=null(tr(cols),D,p)if nh else idm(D)
        assert len(K)==D-h
        I=outquot(idm(D*b),D,b,K,p)
        assert rank(I,p)==b*(D-h)
        QH=outquot(H,D,b,K,p)
        for H0 in Hs[:nh]:assert rank(outquot(H0,D,b,K,p),p)==0
        cap=sum(q*d*d for d,(q,r,s)in zip(ds[nh:],infos[nh:]))
        assert rank(QH,p)<=cap
        assert rank(H,p)<=b*h+cap
        bump('exact_high_quotient_caps')
        if exact:
            rhs=sum(d*d*f for d,f in zip(ds[nh:],fs[nh:]))
            assert b*sum(ps[nh:])<=cap<=rhs
            bump('exact_completed_prefix_caps')
    if exact:
        # increasing degree groups, exact Abel identity and inequality
        vals=sorted(set(ds));P=[];Fv=[]
        for v in vals:
            P.append(b*sum(z for d,z in zip(ds,ps)if d<=v))
            Fv.append(sum(d*d*f for d,f in zip(ds,fs)if d<=v))
        w=[F(1,v*v)for v in vals]
        abelP=w[-1]*P[-1]+sum((w[j]-w[j+1])*P[j]for j in range(len(w)-1))
        abelF=w[-1]*Fv[-1]+sum((w[j]-w[j+1])*Fv[j]for j in range(len(w)-1))
        assert abelP==sum(F(b*z,d*d)for d,z in zip(ds,ps))
        assert abelF==sum(fs) and abelP<=abelF
        bump('exact_prefix_abel_moments')
    return H
for p in (2,3,5,101):
    for D in (3,5,9):
        for ds in ([3,2,1],[2,2,1,1],[3,3,2],[2,1,1,1,1]):
            for _ in range(8):
                Ls=[mat(D,d*d,p)for d in ds]
                pivot_counts(ds,Ls,p);source_flat(ds,Ls,p)
    for a,b,c in [(2,3,2),(2,4,3),(3,3,2)]:
        for _ in range(3):
            blocks=[]
            for d in (1,2,3):
                U=[mat(d,d,p)for _ in range(a*b)];W=[mat(d,d,p)for _ in range(b)];X=[mat(d,d,p)for _ in range(c)]
                L=mat(a*c,d*d,p);blocks.append((U,W,X,L))
            verify_family(a,b,c,blocks,p)
    # Exact coordinate tile reductions with mixed block sizes and common output decoder overlap.
    for a,b,c,rows,cols,inner in [
        (2,3,2,[[0],[1]],[[0,1]],[[0,1],[2]]),
        (3,3,3,[[0],[1,2]],[[0,1],[2]],[[0],[1,2]]),
        (3,4,2,[[0,1,2]],[[0],[1]],[[0],[1,2],[3]])]:
        blocks=[]
        for rs,cs,js in product(rows,cols,inner):
            d=max(len(rs),len(cs),len(js))
            U=[E(d,rs.index(i),js.index(j))if i in rs and j in js else zero(d)for i,j in product(range(a),range(b))]
            W=[E(d,js.index(j),0)if j in js else zero(d)for j in range(b)]
            X=[E(d,0,cs.index(k))if k in cs else zero(d)for k in range(c)]
            L=[sum(E(d,rs.index(i),cs.index(k)),[])if i in rs and k in cs else [0]*(d*d)for i,k in product(range(a),range(c))]
            blocks.append((U,W,X,L))
        # Add two blocks with identical encoders and opposite arbitrary *oblique*
        # output maps, whose contributions cancel in the original reduction.
        d=2;U=[mat(d,d,p)for _ in range(a*b)];W=[mat(d,d,p)for _ in range(b)];X=[mat(d,d,p)for _ in range(c)]
        L=mat(a*c,d*d,p)
        blocks.extend([(U,W,X,L),(U,W,X,[[-v%p for v in r]for r in L])])
        verify_family(a,b,c,blocks,p,True)
        source_flat([len(z[0][0])for z in blocks],[z[-1]for z in blocks],p)
        bump('literal_exact_overlapping_mixed_targets')
# General integer prefix constraints and exact summation by parts independently.
for _ in range(500):
    ds=sorted(rng.sample(range(1,30),rng.randrange(1,9)))
    p=[rng.randrange(1,12)for d in ds]
    b=rng.randrange(1,20)
    # cumulative excess may be consumed at each next degree.
    excess=0;fs=[];P=[];G=[]
    for d,q in zip(ds,p):
        required=b*q-excess
        f=max(F(0),F(required,d*d))+F(rng.randrange(5),d*d)
        excess+=f*d*d-b*q;assert excess>=0
        fs.append(f);P.append((P[-1]if P else 0)+b*q)
        G.append((G[-1]if G else 0)+f*d*d)
        assert P[-1]<=G[-1]
    w=[F(1,d*d)for d in ds]
    ap=w[-1]*P[-1]+sum((w[i]-w[i+1])*P[i]for i in range(len(w)-1))
    ag=w[-1]*G[-1]+sum((w[i]-w[i+1])*G[i]for i in range(len(w)-1))
    assert ap==sum(F(b*q,d*d)for d,q in zip(ds,p))
    assert ag==sum(fs)and ap<=ag
    bump('random_exact_abel_guards')
# For alpha=1/4 choose fourth-power degrees d=s^4, then Jensen x^-8 exact.
for _ in range(2000):
    s=[rng.randrange(1,20)for _ in range(rng.randrange(1,9))]
    p=[rng.randrange(1,10)for _ in s]
    D=sum(p);ex=sum(F(q*x,D)for q,x in zip(p,s));neg=sum(F(q,D*x**8)for q,x in zip(p,s))
    assert neg*ex**8>=1
    for b in (1,2,5,11,101):
        t=max(ex,b*neg)
        assert t**9>=b
        bump('exact_integer_jensen_controls')
print(json.dumps(cnt,sort_keys=True,indent=2))
