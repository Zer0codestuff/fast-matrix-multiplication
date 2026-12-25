from fractions import Fraction as F
import random, math, json
from collections import defaultdict, Counter
rng=random.Random(652139); stats=Counter()
def det(A):
    A=[list(map(F,r)) for r in A];n=len(A);z=F(1)
    for j in range(n):
        i=next((i for i in range(j,n) if A[i][j]),None)
        if i is None:return F(0)
        if i!=j:A[i],A[j]=A[j],A[i];z=-z
        u=A[j][j];z*=u
        for i in range(j+1,n):
            c=A[i][j]/u
            for k in range(j+1,n):A[i][k]-=c*A[j][k]
            A[i][j]=0
    return z
def parity(L):
    return (-1)**sum(x>y for i,x in enumerate(L) for y in L[i+1:])
def calc(A,b,par):
    n=len(A);N=n+1; rr=lambda i:i;cc=lambda i:N+i
    child=[[] for i in range(n)]
    for i in range(1,n):child[par[i]].append(i)
    bags=[set([rr(i),cc(i),rr(n),cc(n)]) for i in range(n)]
    for i in range(1,n):bags[i]|={rr(par[i]),cc(par[i])}
    highest={}
    for i,B in enumerate(bags):
        for v in B:highest.setdefault(v,i)
    forget=[sorted(v for v,p in highest.items() if p==i) for i in range(n)]
    def post(i):return sum([post(j) for j in child[i]],[])+forget[i]
    order=post(0);pos={x:i for i,x in enumerate(order)}; assert len(order)==2*N
    sign=parity([pos[i] for i in range(2*N)])*(-1)**(N*(N-1)//2)
    factors=[[] for i in range(n)];delta=1
    def add(u,v,x):
        nonlocal delta
        i=next(i for i,B in enumerate(bags) if u in B and v in B)
        factors[i].append((pos[u],pos[v],x.numerator,x.denominator));delta*=x.denominator
    for i in range(n):
        for j in range(n):
            if A[i][j]:add(rr(i),cc(j),A[i][j])
        if b[i]:add(rr(i),cc(n),b[i])
    loc=[next(i for i,B in enumerate(bags) if rr(n) in B and cc(j) in B) for j in range(N)]
    def contract(i,marker):
        P={():1}; f=[]
        for j in child[i]:
            Q,g=contract(j,marker);R=defaultdict(int)
            for s,x in P.items():
                for t,y in Q.items():
                    if set(s)&set(t):continue
                    c=(-1)**(len(s)*len(g))*parity(s+t)
                    full=f+list(s)+g+list(t)
                    canonical=f+g+sorted(s+t)
                    # Compare exact permutation sign of the compressed wedge merge.
                    inv={v:a for a,v in enumerate(canonical)}
                    assert c==parity([inv[v] for v in full])
                    stats['boundary_merge_signs']+=1
                    R[tuple(sorted(s+t))]+=c*x*y
            P=R;f+=g
        fac=factors[i]+([(pos[rr(n)],pos[cc(marker)],1,1)] if loc[marker]==i else [])
        for u,v,a,d in fac:
            R=defaultdict(int)
            for s,x in P.items():
                R[s]+=d*x
                if u not in s and v not in s:R[tuple(sorted(s+(u,v)))]+=parity(s+(u,v))*a*x
            P=R
        F0=sorted(pos[v] for v in forget[i]);R=defaultdict(int)
        for s,x in P.items():
            if not set(F0)<=set(s):continue
            t=tuple(v for v in s if v not in F0)
            c=parity(tuple(F0)+t)
            R[t]+=c*x
            stats['exact_forget_controls']+=1
        return R,f+F0
    vals=[]
    for j in range(N):
        p,f=contract(0,j);assert f==list(range(2*N));vals.append(p.get((),0))
    D=det(A);assert vals[n]==sign*delta*D
    for j in range(n):
        C=[r[:] for r in A]
        for i in range(n):C[i][j]=b[i]
        assert vals[j]==-sign*delta*det(C)
        stats['exact_marked_determinants']+=1
        if D:assert -F(vals[j],vals[n])==det(C)/D;stats['exact_coordinates']+=1
    stats['exact_treewidth_systems']+=1
for n in range(1,10):
    for trial in range(10):
        par=[-1]+[(i-1)//2 for i in range(1,n)] if trial%2 else [-1]+[rng.randrange(i) for i in range(1,n)]
        A=[[F(0) for j in range(n)] for i in range(n)]
        for i in range(n):
            A[i][i]=F(rng.randint(-3,3),rng.randint(1,7))
            if i:
                j=par[i];A[i][j]=F(rng.randint(-3,3),rng.randint(1,7));A[j][i]=F(rng.randint(-3,3),rng.randint(1,7))
        b=[F(rng.randint(-4,4),rng.randint(1,11)) for i in range(n)]
        calc(A,b,par)
print(json.dumps(dict(sorted(stats.items())),indent=2,sort_keys=True))
