import json, random
from fractions import Fraction as F
from collections import Counter,deque
C=Counter(); rng=random.Random(1352)
def inv(a):
    n=len(a); b=[[F(a[i][j]) for j in range(n)]+[F(i==j) for j in range(n)] for i in range(n)]
    for i in range(n):
        p=next(j for j in range(i,n) if b[j][i]); b[i],b[p]=b[p],b[i]
        v=b[i][i]; b[i]=[x/v for x in b[i]]
        for j in range(n):
            if j!=i and b[j][i]:
                v=b[j][i]; b[j]=[x-v*y for x,y in zip(b[j],b[i])]
    return [r[n:] for r in b]
def sub(a,I,J): return [[a[i][j] for j in J] for i in I]
def tr(a):return list(map(list,zip(*a)))
def mm(a,b):
    if not a:return []
    if not b:return [[] for _ in a]
    return [[sum((x*y for x,y in zip(r,c)),F(0)) for c in zip(*b)] for r in a]
def fl(x,u):return (x//u)*u
def pow2(k): return F(2**k) if k>=0 else F(1,2**(-k))
def flog(x):
    k=x.numerator.bit_length()-x.denominator.bit_length()
    return k if x>=pow2(k) else k-1
def rd(x,p=30):return fl(x,pow2(flog(x)-p+1)) if x else F(0)
def labels(a,sh):
    n=len(a); ds=[]
    for v in range(n):
        d=[None]*n; d[v]=0; q=deque([v])
        while q:
            x=q.popleft()
            for y in range(n):
                if a[x][y]<0 and d[y] is None: d[y]=d[x]+1; q.append(y)
        ds.append(d)
    ls=[max((sh[v]-ds[v][i],-v) for v in range(n) if ds[v][i] is not None)[1] for i in range(n)]
    H=[i for i in range(n) if any(a[i][j]<0 and ls[i]!=ls[j] for j in range(n))]
    P=[[i for i in range(n) if ls[i]==v] for v in sorted(set(ls))]
    for V in P:
        for i in V:
            for j in V: assert ds[i][j] is not None and ds[i][j]<=2*max(sh); C['weak_diameter_pairs']+=1
        for i in V:
            if i not in H:
                assert all(a[i][j]>=0 or j in V for j in range(n)); C['boundary_neighbor_checks']+=1
    return P,H

def graph(n,edges,slack):
    a=[[F(0) for _ in range(n)] for _ in range(n)]
    for i,j,w in edges: a[i][i]+=w;a[j][j]+=w;a[i][j]-=w;a[j][i]-=w
    for i in range(n):a[i][i]+=slack[i]
    return a

def recurse(a,depth=0,forced=None):
    n=len(a); G=inv(a); C['recursive_nodes']+=1
    alpha=F(1,2**22); upper=pow2(max(1,flog(max(sum(map(abs,r)) for r in a))+2))
    # Exact small-fixture inverse norm guard from row sums, no production algorithm claim.
    g=min(F(1),pow2(-flog(max(sum(r) for r in G))-2))
    assert all(x>=0 for r in G for x in r)
    if n<=3 or depth>=3:
        C['base_nodes']+=1; return [[rd(x) for x in r] for r in G]
    if forced is None:
        opts=[]
        for _ in range(10):
            sh=[rng.randrange(5) for i in range(n)]; P,H=labels(a,sh)
            if 0<len(H)<n:opts.append((len(H),P,H,sh))
        if not opts:
            C['base_nodes']+=1;return [[rd(x) for x in r] for r in G]
        _,P,H,sh=min(opts,key=lambda x:x[0])
    else:
        sh=forced;P,H=labels(a,sh)
    assert len(H)<n
    C['partition_nodes']+=1; C['boundary_vertices']+=len(H)
    hpos={h:i for i,h in enumerate(H)}; I=[i for i in range(n) if i not in H]
    ipos={i:k for k,i in enumerate(I)}
    minw=min((-a[i][j] for i in range(n) for j in range(i+1,n) if a[i][j]<0),default=F(1))
    Q=pow2(max(0,(flog(upper/minw)+1)*2*max(sh)))
    u=pow2(flog(alpha*g**4/(2**20*n**8*upper**8*Q)))
    assert u<=alpha*g**4/(2**20*n**8*upper**8*Q)
    D=[[F(0) for _ in I] for _ in I]; K=[[F(0) for _ in H] for _ in I]; Ktrue=[[F(0) for _ in H] for _ in I]
    E=[[F(0) for _ in H] for _ in H]; S=sub(a,H,H)
    groups=[]
    for V in P:
        J=[i for i in V if i not in H]; T=[i for i in V if i in H]
        Ji=[ipos[i] for i in J]; Ti=[hpos[i] for i in T]
        groups.append((Ji,Ti))
        if not J:continue
        bi=inv(sub(a,J,J)); d=[[fl(x,u) for x in r] for r in bi]
        for i in range(len(J)):
            for j in range(len(J)):
                assert 0<=bi[i][j]-d[i][j]<u; C['absolute_interior_checks']+=1
                if bi[i][j]>0 and d[i][j]==0:C['discarded_positive_local_entries']+=1
                D[Ji[i]][Ji[j]]=d[i][j]
        if not T:continue
        w=[[-a[i][j] for j in T] for i in J]; k=mm(d,w); kt=mm(bi,w)
        q=mm(tr(w),k); qt=mm(tr(w),kt)
        for x,i in enumerate(Ji):
            for y,j in enumerate(Ti):K[i][j]=k[x][y];Ktrue[i][j]=kt[x][y]
        for x,i in enumerate(Ti):
            for y,j in enumerate(Ti):
                E[i][j]+=qt[x][y]-q[x][y];S[i][j]-=q[x][y]
    if H:
        GH=sub(G,H,H); Gs=inv(S)
        for i in range(len(H)):
            assert sum(S[i])>=0
            for j in range(len(H)):
                assert E[i][j]>=0 and (i==j or S[i][j]<=0)
                assert (1-alpha)*GH[i][j]<=Gs[i][j]<=GH[i][j]
                C['schur_relative_checks']+=1
        Y=recurse(S,depth+1)
    else: Y=[]
    Cross=[[F(0) for _ in H] for _ in I]
    for Ji,Ti in groups:
        if not Ji or not Ti:continue
        r=Ti[0]; scale=Y[r]; bank=[]
        for j in Ti:
            row=[]
            for h in range(len(H)):
                if not scale[h]: assert Y[j][h]==0;z=F(0);C['zero_scale_checks']+=1
                else: z=Y[j][h]/scale[h];assert z<=2*Q
                row.append(fl(z,u));C['normalized_cross_checks']+=1
            bank.append(row)
        v=mm(sub(K,Ji,Ti),bank)
        for x,i in enumerate(Ji):
            for h in range(len(H)):
                Cross[i][h]=rd(v[x][h]*scale[h]); assert 0<=Cross[i][h]<=G[I[i]][H[h]]
    Pout=[[F(0) for _ in I] for _ in I]
    for Ji,Ti in groups:
        if not Ji or not Ti:continue
        r=Ti[0]; scale=[row[r] for row in Cross]; bank=[]
        for i in range(len(I)):
            row=[]
            for j in Ti:
                if not scale[i]:assert Cross[i][j]==0;z=F(0);C['zero_scale_checks']+=1
                else:z=Cross[i][j]/scale[i];assert z<=2*Q
                row.append(fl(z,u));C['normalized_reconstruct_checks']+=1
            bank.append(row)
        v=mm(bank,tr(sub(K,Ji,Ti)))
        for i in range(len(I)):
            for y,j in enumerate(Ji):Pout[i][j]=rd(v[i][y]*scale[i])
    X=[[F(0) for _ in range(n)] for _ in range(n)]
    for i,x in enumerate(H):
        for j,y in enumerate(H):X[x][y]=Y[i][j]
    for i,x in enumerate(I):
        for j,y in enumerate(H):X[x][y]=X[y][x]=Cross[i][j]
        for j,y in enumerate(I):X[x][y]=rd(D[i][j]+Pout[i][j])
    for i in range(n):
        for j in range(n):
            X[i][j]=min(X[i][j],X[j][i]);assert (1-F(1,1000))*G[i][j]<=X[i][j]<=G[i][j];C['all_inverse_entries']+=1
    return X

for n in range(5,13):
    for trial in range(6):
        edges=[(i,j,F(rng.randrange(1,6),2**rng.randrange(3))) for i in range(n) for j in range(i+1,n) if rng.random()<.25]
        a=graph(n,edges,[F(rng.randrange(1,5)) for _ in range(n)])
        recurse(a); C['random_graphs']+=1
# Path with long local induced distance, but one common cluster & short full distances via its boundary hub.
n=36;edges=[(i,i+1,F(1)) for i in range(n-3)]+[(i,n-2,F(1)) for i in range(n-2)]+[(n-2,n-1,F(1))]
a=graph(n,edges,[F(2**24)]*n);recurse(a,forced=[0]*(n-2)+[4,4]); C['hub_fixture']+=1
assert C['discarded_positive_local_entries']>0 and C['normalized_reconstruct_checks']>0 and C['schur_relative_checks']>0
for n in range(2,5):
    for trial in range(10):
        A=[[rng.randrange(7) for _ in range(n)] for _ in range(n)];B=[[rng.randrange(7) for _ in range(n)] for _ in range(n)]
        M=2**(flog(F(4096*(6*n+1)**3))+1); edges=[(i,n+j,F(A[i][j])) for i in range(n) for j in range(n) if A[i][j]]+[(n+i,2*n+j,F(B[i][j])) for i in range(n) for j in range(n) if B[i][j]]
        d=[F(M)]*(3*n)
        for i,j,w in edges:d[i]-=w;d[j]-=w
        G=inv(graph(3*n,edges,d)); AB=mm(A,B)
        for i in range(n):
            for j in range(n):
                y=rd(G[i][2*n+j],max(20,(64*(36*n+1)).bit_length()+3))*M**3
                assert abs(y-AB[i][j])<F(1,2);C['exact_MM_recovered_entries']+=1
print(json.dumps(dict(sorted(C.items())),sort_keys=True,indent=2))
