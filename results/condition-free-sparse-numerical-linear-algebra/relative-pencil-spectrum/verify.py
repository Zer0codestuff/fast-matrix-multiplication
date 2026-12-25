from fractions import Fraction as F
import random,itertools as it,math,json
from collections import Counter,defaultdict
rng=random.Random(141939);st=Counter()
def T(A):return [list(r) for r in zip(*A)]
def mm(A,B):return [[sum(x*y for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def add(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def sc(c,A):return [[c*x for x in a]for a in A]
def sub(A,B):return add(A,sc(-1,B))
def ind(A,I,J):return [[A[i][j] for j in J]for i in I]
def inv(A):
    A=[list(map(F,r))+[F(int(i==j)) for j in range(len(A))] for i,r in enumerate(A)];n=len(A)
    for i in range(n):
        j=next(j for j in range(i,n) if A[j][i]);A[j],A[i]=A[i],A[j]
        a=A[i][i];A[i]=[x/a for x in A[i]]
        for j in range(n):
            if j!=i:
                a=A[j][i];A[j]=[x-a*y for x,y in zip(A[j],A[i])]
    return [r[n:] for r in A]
def sch(A,I,J):
    B=ind(A,J,J)
    if not I:return B
    return sub(B,mm(mm(ind(A,J,I),inv(ind(A,I,I))),ind(A,I,J)))
def inertia(M):
    A=[list(map(F,a)) for a in M]; c=[0,0,0]
    while A:
        n=len(A); k=next((i for i in range(n)if A[i][i]),None)
        if k is not None:
            c[int(A[k][k]>0)]+=1;I=[k]
        else:
            p=next(((i,j)for i in range(n)for j in range(i)if A[i][j]),None)
            if p is None:c[2]+=n;break
            c[0]+=1;c[1]+=1;I=list(p)
        A=sch(A,I,[j for j in range(n) if j not in I])
    return tuple(c) # negative, positive, zero
def rows_ind(C):
    R=[]; P=[]
    for i,row in enumerate(C):
        a=row[:]
        for j,b in P:
            f=a[j];a=[x-f*y for x,y in zip(a,b)]
        j=next((j for j in range(len(a)) if a[j]),None)
        if j is not None:
            P.append((j,[x/a[j] for x in a]));R.append(i)
    return R
# Exact original-label deferred radical DP on tree bags, never modify retained coordinates.
def treein(A,par):
    n=len(A);children=[[]for _ in range(n)]
    for i in range(1,n):children[par[i]].append(i)
    def rec(v):
        B=[] if v==0 else [par[v]]; outer=B+[v]; M={(i,j):F(0) for i in outer for j in outer};P=[];counts=[0,0,0];active=outer[:]
        M[v,v]=A[v][v]
        if B:M[v,B[0]]=M[B[0],v]=A[v][B[0]]
        for u in children[v]:
            lab,Q,P0,c=rec(u);P+=P0;counts=[x+y for x,y in zip(counts,c)]
            for i in lab:
                if i not in active:active.append(i)
            for i,p in enumerate(lab):
                for j,q in enumerate(lab):M[p,q]=M.get((p,q),0)+Q[i][j]
        Q=[[M.get((i,j),F(0)) for j in active] for i in active]
        while True:
            inside=[j for j,i in enumerate(active)if i not in B]
            p=next((j for j in inside if Q[j][j]),None)
            if p is not None:counts[int(Q[p][p]>0)]+=1;I=[p]
            else:
                r=next(((i,j) for i in inside for j in inside if i>j and Q[i][j]),None)
                if r is None:break
                I=list(r);counts[0]+=1;counts[1]+=1;st['two_by_two_pivots']+=1
            keep=[j for j in range(len(active)) if j not in I]
            P += [active[i]for i in I];Q=sch(Q,I,keep);active=[active[i]for i in keep];st['principal_label_pivots']+=len(I)
        inside=[j for j,i in enumerate(active) if i not in B];bi=[active.index(i)for i in B]
        C=ind(Q,inside,bi);R=rows_ind(C)
        keep=bi+[inside[j]for j in R];counts[2]+=len(inside)-len(R)
        st['deferred_radical_retained']+=len(R);st['dependent_radical_drops']+=len(inside)-len(R)
        lab=[active[i]for i in keep];out=ind(Q,keep,keep)
        # Compare literal Schur to original selected coordinates: boundary diag assigned elsewhere.
        original=[r[:]for r in A]
        if B:original[B[0]][B[0]]=F(0)
        ref=sch(original,P,lab);assert out==ref
        st['original_label_schur_entries']+=len(lab)**2
        return lab,out,P,counts
    lab,Q,P,c=rec(0);assert not lab and tuple(c)==inertia(A)
for n in range(1,13):
    for j in range(20):
        par=[-1]+[(i-1)//2 if j%2 else rng.randrange(i) for i in range(1,n)]
        A=[[F(0)for _ in range(n)]for _ in range(n)]
        for i in range(n):
            A[i][i]=F(rng.choice([0,0,-2,-1,1,2]),rng.randint(1,5))
            if i:A[i][par[i]]=A[par[i]][i]=F(rng.randint(-2,2),rng.randint(1,5))
        treein(A,par);st['exact_sparse_inertia']+=1
# Exact rational Laurent dicts (finite coefficients truncated after every operation).
def clean(D,cap):return {j:a for j,a in D.items() if a and j<=cap}
def sa(a,b,cap):
    D=defaultdict(F,a)
    for j,v in b.items():D[j]+=v
    return clean(D,cap)
def sm(a,b,cap):
    D=defaultdict(F)
    for i,x in a.items():
        for j,y in b.items():
            if i+j<=cap:D[i+j]+=x*y
    return clean(D,cap)
def sn(a):return {j:-v for j,v in a.items()}
def sdet(A,cap):
    n=len(A);R={}
    for p in it.permutations(range(n)):
        a={0:F((-1)**sum(p[i]>p[j]for i in range(n)for j in range(i+1,n)))}
        # input Laurent order >=-1; keep extra degrees until final product.
        for i in range(n):a=sm(a,A[i][p[i]],cap+n-i-1)
        R=sa(R,a,cap)
    return R
def sd(a,b,cap):
    if not a:return {}
    av=min(a);bv=min(b);low=av-bv;D={}
    for k in range(low,cap+1):
        v=a.get(k+bv,F(0))-sum(b.get(j,F(0))*D.get(k+bv-j,F(0))for j in b if j>bv)
        if v:D[k]=v/b[bv]
    return D
def sinv(A,cap):
    n=len(A);D=sdet(A,cap+3*n+5);assert D and -n<=min(D)<=n
    st['exact_laurent_determinants']+=1
    R=[]
    for i in range(n):
        r=[]
        for j in range(n):
            B=ind(A,[a for a in range(n)if a!=j],[a for a in range(n)if a!=i])
            N=sdet(B,cap+3*n+5)
            if (i+j)%2:N=sn(N)
            a=sd(N,D,cap);assert not a or min(a)>=-1
            r.append(a);st['bounded_inverse_valuation']+=1
        R.append(r)
    return R
def smm(A,B,cap):
    out=[]
    for a in A:
        r=[]
        for b in T(B):
            z={}
            for x,y in zip(a,b):z=sa(z,sm(x,y,cap),cap)
            r.append(z)
        out.append(r)
    return out
def ssch(A,I,J,cap):
    B=ind(A,J,J)
    if not I:return B
    C=smm(smm(ind(A,J,I),sinv(ind(A,I,I),cap+2),cap+1),ind(A,I,J),cap)
    return [[sa(x,sn(y),cap)for x,y in zip(a,b)]for a,b in zip(B,C)]
def block(D,L,H0):
    return [D[i]+T(L)[i]for i in range(len(D))]+[L[i]+H0[i]for i in range(len(L))]
def dg(d):return [[F(d[i])if i==j else F(0)for j in range(len(d))]for i in range(len(d))]
def jet(H,G):
    return [[clean({0:x,1:-y},50)for x,y in zip(a,b)]for a,b in zip(H,G)]
for trial in range(24):
    h=4;b=2;n=h+b
    lam=[F(-2,3),F(0),F(0),F(4,5)] if trial%3 else [F(0)]*h
    L=[[F(rng.randint(-4,4),rng.randint(1,5))for _ in range(h)]for _ in range(b)]
    H0=[[F(rng.randint(-2,2)),F(1,3)],[F(1,3),F(rng.randint(-2,2))]]
    G0=[[F(2),F(1,4)],[F(1,4),F(3)]]
    Hr=block(dg(lam),L,H0);Gr=block(dg([1]*h),[[F(0)]*h for _ in range(b)],G0)
    J=dg([1]*n)
    for i in range(h):
        for j in range(i+1,n):J[i][j]=F(rng.randint(-2,2),rng.randint(1,6))
    H=mm(mm(T(J),Hr),J);G=mm(mm(T(J),Gr),J)
    E=jet(H,G); U=ssch(E,[0,1],[2,3,4,5],28);V=ssch(U,[0,1],[2,3],1)
    Kplus=dg([1/x if x else 0 for x in lam]);P0=dg([int(x==0)for x in lam])
    P=mm(mm(L,P0),T(L));S0=sub(H0,mm(mm(L,Kplus),T(L)));M=add(G0,mm(mm(L,mm(Kplus,Kplus)),T(L)))
    for i in range(b):
        for j in range(b):
            assert V[i][j].get(-1,0)==P[i][j] and V[i][j].get(0,0)==S0[i][j] and V[i][j].get(1,0)==-M[i][j]
            st['exact_small_jet_entries']+=3
    E=jet(G,H);U=ssch(E,[0,1],[2,3,4,5],28);V=ssch(U,[0,1],[2,3],2)
    LL=mm(L,T(L))
    for i in range(b):
        for j in range(b):
            assert V[i][j].get(0,0)==G0[i][j] and V[i][j].get(1,0)==-H0[i][j] and V[i][j].get(2,0)==-LL[i][j]
            st['exact_large_jet_entries']+=3
    eta=F(1,16)
    for t,hat,c in [(F(1,2**12),add(add(sc(2**12,P),S0),sc(-F(1,2**12),M)),sum(x<=0 for x in lam)),(F(2**12),add(add(H0,sc(-2**12,G0)),sc(F(1,2**12),LL)),h)]:
        lo=t*(1-eta);hi=t*(1+eta)
        A=sub(H,sc(lo,G));B=sub(H,sc(hi,G))
        Slo=sch(A,list(range(h)),[h,h+1]);Shi=sch(B,list(range(h)),[h,h+1])
        assert inertia(sub(Slo,hat))[0]==0 and inertia(sub(hat,Shi))[0]==0
        count=c+inertia(hat)[0]
        assert inertia(A)[0]<=count<=inertia(B)[0]
        st['exact_loewner_brackets']+=2;st['exact_buffered_counts']+=1
        if not any(lam):st['full_local_kernel_counts']+=1
# Grid ordinal controls on rational diagonal spectra with arbitrary permissible count oracle.
def power(e):return F(2**e)if e>=0 else F(1,2**(-e))
for trial in range(70):
    roots=sorted([power(rng.randint(-18,18))*F(rng.randint(8,16),8)for _ in range(35)])
    eta=F(1,2**12);q0=8;cache={}
    def count(t):
        if t not in cache:
            lo=sum(x<t*(1-eta)for x in roots);hi=sum(x<t*(1+eta)for x in roots)
            cache[t]=rng.randint(lo,hi)
        return cache[t]
    J=[]
    def walk(a,b):
        ca=count(power(a));cb=count(power(b));assert ca<=cb
        if ca==cb:return
        if b-a==1:J.append((a,ca,cb));return
        m=(a+b)//2;walk(a,m);walk(m,b)
    walk(-20,21)
    assert sum(cb-ca for _,ca,cb in J)==len(roots)
    for e,ca,cb in J:
        step=power(e)/q0
        grid=[power(e)+i*step for i in range(q0+1)]
        for a,b in zip(grid,grid[1:]):
            p=count(a);q=count(b);assert p<=q
            for j in range(p,q):
                assert a*(1-eta)<=roots[j]<b*(1+eta)
                st['ordinal_grid_controls']+=1
    st['occupied_grade_jumps']+=len(J)
print(json.dumps(dict(sorted(st.items())),indent=2,sort_keys=True))
