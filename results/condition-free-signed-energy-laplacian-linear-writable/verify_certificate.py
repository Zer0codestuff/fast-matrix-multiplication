#!/usr/bin/env python3
from fractions import Fraction as F
import random,json
from collections import Counter
rng=random.Random(8012251318);counts=Counter()

def dot(a,b):return sum((x*y for x,y in zip(a,b)),F(0))
def mv(A,x):return [dot(r,x) for r in A]
def quad(A,x):return dot(x,mv(A,x))
def inv(A):
    n=len(A);a=[[F(x) for x in row]+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
    for j in range(n):
        k=next(i for i in range(j,n) if a[i][j]);a[j],a[k]=a[k],a[j]
        d=a[j][j];a[j]=[x/d for x in a[j]]
        for i in range(n):
            if i!=j and a[i][j]:
                q=a[i][j];a[i]=[x-q*y for x,y in zip(a[i],a[j])]
    return [r[n:] for r in a]
def rounded(x,h):return int(x/h)*h
def pw(k):return F(2)**k

def path_action(n,parents,Tw,E,y,h):
    r=n-1
    children=[[] for i in range(n)]
    for t in range(1,n):children[parents[t]].append(t)
    sz=[1]*n;depth=[0]*n
    for v in range(1,n):depth[v]=depth[parents[v]]+1
    for v in range(n-1,0,-1):sz[parents[v]]+=sz[v]
    heavy=[max(cs,key=lambda v:sz[v]) if cs else None for cs in children]
    head=[None]*n;pos=[None]*n;chains={}
    def new_chain(v,k):
        head[v]=k;pos[v]=len(chains[k]);chains[k].append(v)
        if heavy[v] is not None:new_chain(heavy[v],k)
        for t in children[v]:
            if t!=heavy[v]:chains[t]=[];new_chain(t,t)
    chains[0]=[];new_chain(0,0)
    # Node keys=(chain,lo,hi); dummy root has zero contribution and is never queried.
    d={i:pw(-(Tw[i].numerator.bit_length()-Tw[i].denominator.bit_length())//2-1) for i in range(1,n)}
    # All Tw are powers of four; this d is exactly half the reciprocal square root.
    assert all(Tw[t]*d[t]**2==F(1,4) for t in d)
    d[0]=F(1);Y={0:F(0),**{t:y[t-1] for t in range(1,n)}}
    D={};s={};acc={};nodes={}
    def build(k,a,b):
        I=(k,a,b);acc[I]=F(0)
        if b-a==1:
            t=chains[k][a];D[I]=d[t];s[I]=rounded(Y[t],h);nodes[I]=[]
        else:
            c=(a+b)//2;L=build(k,a,c);R=build(k,c,b);nodes[I]=[L,R]
            D[I]=max(D[L],D[R])
            s[I]=rounded(s[L]*D[L]/D[I]+s[R]*D[R]/D[I],h)
        return I
    root={k:build(k,0,len(v)) for k,v in chains.items()}
    def cover(I,a,b,out,sg):
        _,lo,hi=I
        if b<=lo or hi<=a:return
        if a<=lo and hi<=b:out.append((I,sg));return
        for J in nodes[I]:cover(J,a,b,out,sg)
    def paths(u,v):
        out=[]
        while head[u]!=head[v]:
            if depth[head[u]]>=depth[head[v]]:
                k=head[u];cover(root[k],0,pos[u]+1,out,1);u=parents[k]
            else:
                k=head[v];cover(root[k],0,pos[v]+1,out,-1);v=parents[k]
        if pos[u]>pos[v]:cover(root[head[u]],pos[v]+1,pos[u]+1,out,1)
        elif pos[v]>pos[u]:cover(root[head[v]],pos[u]+1,pos[v]+1,out,-1)
        return out
    def direct(u,v):
        z=[0]*r
        while u!=v:
            if depth[u]>=depth[v]:z[u-1]+=1;u=parents[u]
            else:z[v-1]-=1;v=parents[v]
        return z
    A=[[F(0) for _ in range(r)] for _ in range(r)];Ps=[]
    for u,v,w in E:
        de=pw(-(w.numerator.bit_length()-w.denominator.bit_length())//2-1)
        exact=direct(u,v);actual=[0]*r
        out=paths(u,v)
        for I,sg in out:
            k,a,b=I
            for t in chains[k][a:b]:
                assert t>0
                actual[t-1]+=sg
            assert D[I]/de<=2 and D[I]*w*de<=1
        assert exact==actual;counts['canonical_paths']+=1
        row=[exact[t-1]*d[t] for t in range(1,n)]
        pe=rounded(sum((sg*s[I]*D[I]/de for I,sg in out),F(0)),h)
        assert abs(pe-dot(row,y)/de)<=4*n*h
        Ps.append(w*de*pe)
        for I,sg in out:acc[I]=rounded(acc[I]+rounded(sg*D[I]*w*de*pe,h),h)
        for i in range(r):
            for j in range(r):A[i][j]+=w*row[i]*row[j]
    out=[F(0)]*r
    def descend(I,total):
        k,a,b=I
        # total is exact accumulator in this node's normalized units.
        total=rounded(total+acc[I],h)
        if b-a==1:
            t=chains[k][a]
            if t:out[t-1]=total
        else:
            for J in nodes[I]:descend(J,rounded(total*D[J]/D[I],h))
    for k,I in root.items():descend(I,F(0))
    assert all(abs(a-b)<=32*n*len(E)*h for a,b in zip(out,mv(A,y)))
    counts['path_matvec_coordinates']+=r
    return A,Ps,d,out
for _ in range(64):
    n=rng.randint(3,10);r=n-1
    parents=[0]+[rng.randrange(t) for t in range(1,n)]
    Tw={t:pw(2*rng.choice([-110,-55,-2,0,1,62,132])) for t in range(1,n)}
    E=[(t,parents[t],Tw[t]) for t in range(1,n)]
    # Non-tree edges have weight no larger than their min tree path: T is maximum.
    depth=[0]*n
    for t in range(1,n):depth[t]=depth[parents[t]]+1
    for _extra in range(rng.randrange(2*n)):
        u,v=rng.sample(range(n),2);i,j=u,v;used=[]
        while i!=j:
            if depth[i]>=depth[j]:used.append(Tw[i]);i=parents[i]
            else:used.append(Tw[j]);j=parents[j]
        E.append((u,v,min(used)*pw(-2*rng.randrange(0,5))))
    z=[F(rng.randint(-6,6),4) for _ in range(r)]
    if not any(z):z[0]=1
    h=pw(-72);A,_,d,_=path_action(n,parents,Tw,E,z,h)
    K=inv(A);y=mv(K,z);yr=[rounded(v,h) for v in y]
    A2,Ps,d,rhs=path_action(n,parents,Tw,E,yr,h);assert A==A2
    C0=n*len(E);eps=F(1,100);err=32*n*len(E)*h
    assert max(abs(x-v) for x,v in zip(z,rhs))+err<=eps/(64*n*C0)
    dif=[a-b for a,b in zip(y,yr)]
    assert quad(A,dif)<=eps**2*quad(K,z);counts['accepted_certificates']+=1
    # Grounded b=B D^-1 z. All tree flow currents restore exact residual.
    b=[F(0)]*n
    for t in range(1,n):
        q=z[t-1]/d[t];b[t]+=q;b[parents[t]]-=q
    residual=b.copy();fhat=Ps[:]
    for k,(u,v,w) in enumerate(E[r:],r):
        residual[u]-=fhat[k];residual[v]+=fhat[k]
    for t in range(n-1,0,-1):
        fhat[t-1]=residual[t];residual[parents[t]]+=residual[t]
    assert residual[0]==0
    check=[F(0)]*n
    for f,(u,v,w) in zip(fhat,E):check[u]+=f;check[v]-=f
    assert check==b;counts['exact_feasible_flows']+=1
    # Exact electrical optimum via potentials.
    X=[F(0)]*n
    for t in range(1,n):X[t]=X[parents[t]]+d[t]*y[t-1]
    fs=[w*(X[u]-X[v]) for u,v,w in E]
    optim=sum(f*f/e[2] for f,e in zip(fs,E));actual=sum(f*f/e[2] for f,e in zip(fhat,E))
    de=[a-b for a,b in zip(fhat,fs)]
    assert sum(a*b/e[2] for a,b,e in zip(fs,de,E))==0
    assert actual==optim+sum(f*f/e[2] for f,e in zip(de,E))
    assert actual<=(1+eps)*optim;counts['flow_energy_identities']+=1
for _ in range(150):
    n=rng.randint(2,7);J=[[F(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i):
            w=F(rng.randint(-5,5));J[i][j]=J[j][i]=w
            J[i][i]+=abs(w);J[j][j]+=abs(w)
    for i in range(n):J[i][i]+=1
    H=[[F(0) for _ in range(2*n)] for _ in range(2*n)]
    for i in range(n):H[i][i]=H[i+n][i+n]=J[i][i]
    for i in range(n):
        for j in range(i):
            w=J[i][j]
            pairs=[(i,j),(i+n,j+n)] if w<=0 else [(i,j+n),(i+n,j)]
            for a,b in pairs:H[a][b]=H[b][a]=-abs(w)
    x=[F(rng.randint(-5,5),3) for _ in range(n)];v=x+[-q for q in x]
    q=mv(J,x)
    assert mv(H,v)==q+[-a for a in q]
    assert quad(H,v)==2*quad(J,x)
    a=[F(rng.randint(-8,8),5) for _ in range(2*n)]
    odd=[(a[i]-a[i+n])/2 for i in range(n)]
    o=odd+[-q for q in odd]
    assert quad(H,o)<=quad(H,a)
    counts['double_sheet_identities']+=1
assert counts['exact_feasible_flows']==64
print(json.dumps(dict(sorted(counts.items())),indent=2))
