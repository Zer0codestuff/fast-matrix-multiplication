#!/usr/bin/env python3
from fractions import Fraction as F
import random,json
from collections import Counter,defaultdict
rng=random.Random(2512251312)
counts=Counter()

def powi(base,e): return F(base)**e
def floorlog(x,base=2):
    if base==2:
        j=x.numerator.bit_length()-x.denominator.bit_length()
    else:
        j=(x.numerator.bit_length()-x.denominator.bit_length())//2
    while x<powi(base,j):j-=1
    while x>=powi(base,j+1):j+=1
    return j
def dot(a,b):return sum((x*y for x,y in zip(a,b)),F(0))
def mv(A,x):return [dot(r,x) for r in A]
def quad(A,x):return dot(x,mv(A,x))
def inv(A):
    a=[[F(x) for x in row]+[F(i==j) for j in range(len(A))] for i,row in enumerate(A)]
    n=len(a)
    for j in range(n):
        k=next(i for i in range(j,n) if a[i][j])
        a[j],a[k]=a[k],a[j]
        d=a[j][j];a[j]=[x/d for x in a[j]]
        for i in range(n):
            if i==j:continue
            u=a[i][j]
            if u:a[i]=[x-u*y for x,y in zip(a[i],a[j])]
    return [r[n:] for r in a]
class UF:
    def __init__(self,n):self.p=list(range(n))
    def root(self,v):
        while self.p[v]!=v:
            self.p[v]=self.p[self.p[v]];v=self.p[v]
        return v
    def add(self,u,v):
        u,v=self.root(u),self.root(v)
        if u==v:return False
        self.p[u]=v;return True
def mst(n,E):
    f=UF(n); T=[]
    for e in sorted(E,key=lambda e:e[2],reverse=True):
        if f.add(*e[:2]):T.append(e)
    assert len(T)==n-1
    return T
def lap_inv(n,E):
    f=UF(n)
    for u,v,w in E:
        if u!=v:f.add(u,v)
    comp=defaultdict(list)
    for u in range(n):comp[f.root(u)].append(u)
    L=[[F(0) for _ in range(n)] for _ in range(n)]
    for u,v,w in E:
        if u!=v:
            L[u][u]+=w;L[v][v]+=w;L[u][v]-=w;L[v][u]-=w
    K=[[F(0) for _ in range(n)] for _ in range(n)]
    for V in comp.values():
        S=V[1:]
        if not S:continue
        X=inv([[L[i][j] for j in S] for i in S])
        for a,i in enumerate(S):
            for b,j in enumerate(S):K[i][j]=X[a][b]
    return K,comp
def dip(G,u,v,s,t):
    return G[u][s]-G[u][t]-G[v][s]+G[v][t]
def transfer(G,T,d,ids,labels=None):
    if labels is None:labels=list(range(len(G)))
    return [[dip(G,labels[T[i][0]],labels[T[i][1]],labels[T[j][0]],labels[T[j][1]])/(d[i]*d[j]) for j in ids] for i in ids]
def window(n,E,T,c,P):
    UF0=UF(n)
    for u,v,w in T:
        if w>c*P:UF0.add(u,v)
    labels=[UF0.root(i) for i in range(n)]
    low=[e for e in E if e[2]>=c/P]
    middle=[(labels[u],labels[v],w) for u,v,w in low if w<=c*P and labels[u]!=labels[v]]
    used={u for e in middle for u in e[:2]}
    goodT=[(labels[u],labels[v],w) for u,v,w in T if c/P<=w<=c*P and labels[u]!=labels[v]]
    assert used<={u for e in goodT for u in e[:2]}
    loc={u:i for i,u in enumerate(sorted(set(labels)))}
    mapped=[loc[i] for i in labels]
    EH=[(loc[u],loc[v],w) for u,v,w in middle]
    counts['middle_edges']+=len(middle);counts['middle_vertices']+=len(used)
    counts['dropped_edges']+=len(E)-len(low)
    counts['contracted_tree_edges']+=sum(w>c*P for _,_,w in T)
    return low,EH,mapped
def pathb(n,T,u,v):
    bag=[[] for _ in range(n)]
    for i,j,w in T:bag[i].append((j,w));bag[j].append((i,w))
    def rec(k,p,m):
        if k==v:return m
        for j,w in bag[k]:
            if j==p:continue
            res=rec(j,k,w if m is None else min(w,m))
            if res is not None:return res
        return None
    return rec(u,-1,None)
def check_graph(n,E):
    m=len(E);r=n-1;T=mst(n,E)
    d=[powi(2,-(floorlog(w)//2+1)) for _,_,w in T]
    for (_,_,w),h in zip(T,d):assert F(1,4)<=w*h*h<=1
    G,_=lap_inv(n,E);ids=list(range(r));K=transfer(G,T,d,ids);A=inv(K)
    for i in ids:
        for j in ids:
            w,v=T[i][2],T[j][2]
            assert K[i][j]**2<=16*min(w/v,v/w);counts['transfer_decay']+=1
    eps=F(1,30);eta=eps/(8*m*n)
    Q=powi(4,1)
    while Q<(128*n/eta)**2:Q*=4
    P=powi(4,1)
    while P<1024*n**3*(m+1)**2*Q/eta:P*=4
    bins=sorted({floorlog(w,4) for _,_,w in T})
    z=[F(rng.randint(-5,5),rng.randint(1,5)) for _ in ids]
    if not any(z):z[0]=1
    y=mv(K,z);yhat=[None]*r
    for j in bins:
        c=powi(4,j);S=[i for i in ids if c/Q<=T[i][2]<=4*c*Q]
        B=[i for i in ids if c<=T[i][2]<4*c]
        E_D,E_H,labels=window(n,E,T,c,P)
        Dg,ds=lap_inv(n,E_D);Hg,hs=lap_inv(max(labels)+1,E_H)
        assert all(labels[T[i][0]]!=labels[T[i][1]] for i in S)
        X=[[K[i][j] for j in S] for i in S]
        Y=transfer(Dg,T,d,S);W=transfer(Hg,T,d,S,labels)
        for q in [[F(i==k) for i in range(len(S))] for k in range(len(S))]+[[F(rng.randint(-4,4)) for i in S] for _ in range(10)]:
            v=dot(q,q);e,ed,eh=quad(X,q),quad(Y,q),quad(W,q)
            assert 0<=ed-e<=16*m*n*Q/P*v
            assert 0<=ed-eh<=256*n*n*(m+1)**2*Q/P*v
            counts['signed_local_energies']+=1
        for ii,i in enumerate(S):
            if i in B:
                yhat[i]=dot(W[ii],[z[k] for k in S])
                counts['assembled_rows']+=1
    assert all(v is not None for v in yhat)
    err=[v-w for v,w in zip(yhat,y)]
    assert dot(err,err)<=eta*eta*dot(z,z)
    assert quad(A,err)<=eps*eps*quad(A,y)
    counts['energy_solved']+=1
    # Resistance-specific window: much narrower than the block solver.
    R=powi(4,1)
    while R<1024*n*m*(m+1)**2/eps:R*=4
    bank={}
    for u in range(n):
        for v in range(u):
            a=pathb(n,T,u,v);j=floorlog(a,4);c=powi(4,j)
            if j not in bank:
                _,EH,l=window(n,E,T,c,R);H,_=lap_inv(max(l)+1,EH);bank[j]=(H,l)
            H,l=bank[j]
            old=dip(G,u,v,u,v);new=dip(H,l[u],l[v],l[u],l[v])
            assert F(1,m)/a<=old<=n/a
            assert (1-eps)*old<=new<=(1+eps)*old
            counts['resistance_pairs']+=1
    counts['graphs']+=1
# Different actual scales: some tightly spaced, some beyond the far margins.
for case in range(55):
    n=rng.randint(3,8)
    E=[]
    for i in range(1,n):
        j=rng.randrange(i);e=rng.choice([-100,-45,-3,0,2,47,105])
        E.append((i,j,rng.randint(1,7)*powi(4,e)))
    for i in range(n):
        for j in range(i):
            if rng.randrange(3)==0:E.append((i,j,rng.randint(1,7)*powi(4,rng.choice([-150,-48,-2,1,44,150]))))
    check_graph(n,E)
# Exact sparse radix controls: independent ordinary rational expansion for short cases,
# plus no huge expansion for the explicit giant-gap cancellation.
def radix(items):
    w=max(6,(16*(sum(abs(a) for a,e in items)+2)).bit_length())
    R=1<<w;A=defaultdict(int)
    for a,e in items:
        q,r=divmod(e,w);A[q]+=a<<r
    B=defaultdict(int)
    for q,a in A.items():
        k=(a+R//2)//R;B[q]+=a-R*k;B[q+1]+=k
    B={i:a for i,a in B.items() if a}
    assert all(4*abs(a)<3*R for a in B.values())
    return R,B
for case in range(800):
    items=[(rng.randint(-32,32),rng.randint(-500,500)) for _ in range(rng.randint(1,20))]
    R,B=radix(items);v=sum((F(a)*powi(2,e) for a,e in items),F(0))
    assert v==sum((a*powi(R,i) for i,a in B.items()),F(0))
    if B:assert (B[max(B)]>0)==(v>0)
    else:assert v==0
    counts['radix_exact']+=1
R,B=radix([(7,10**18),(-7,10**18),(3,-10**18)])
assert len(B)<=2 and B[max(B)]>0;counts['giant_gap_sign']+=1
# Vertex-output lower fixture with literal compact RHS and equal energies.
for H in [20,100,200]:
    E=[(0,1,powi(2,-H)),(1,2,powi(2,H)),(1,3,powi(2,H))]
    G,_=lap_inv(4,E);b=[-powi(2,-H//2),powi(2,-H//2),powi(2,H//2),-powi(2,H//2)]
    x=mv(G,b)
    assert x[1]==powi(2,H//2) and x[2]-x[1]==powi(2,-H//2) and x[3]-x[1]==-powi(2,-H//2)
    assert all(w*(x[u]-x[v])**2==1 for u,v,w in E);counts['output_obstruction']+=1
assert counts['dropped_edges'] and counts['contracted_tree_edges'] and counts['middle_vertices']
print(json.dumps(dict(sorted(counts.items())),indent=2))
