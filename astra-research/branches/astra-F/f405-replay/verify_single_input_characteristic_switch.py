from collections import Counter, defaultdict
from itertools import product, combinations
from fractions import Fraction
from pathlib import Path
import random,json
rng=random.Random(405);R=Counter()

def rank(rows,p):
    H={}
    for row in rows:
        L={i:(z%p if p else Fraction(z)) for i,z in row.items() if (z%p if p else z)}
        while L:
            j=min(L);z=L[j]
            if j not in H:
                c=pow(z,-1,p) if p else 1/z
                H[j]={i:(c*w)%p if p else c*w for i,w in L.items()};break
            for i,c in H[j].items():
                a=L.get(i,0)-z*c
                if p:a%=p
                if a:L[i]=a
                else:L.pop(i,None)
    return len(H)
def add(A,i,a):
    A[i]=A.get(i,0)+a
    if not A[i]:A.pop(i,None)
def equal(A,B):
    return all({i:x for i,x in a.items() if x}=={i:x for i,x in b.items() if x} for a,b in zip(A,B))

class Program:
    def __init__(self,n):
        self.n=n;self.W=[{i:1} for i in range(n)];self.C=[];self.D=[0]*n;self.E=[]
    def add(self,*S):
        assert len(set(S))==len(S)
        j=len(self.W);w={}
        for i in S:
            for a,x in self.W[i].items():add(w,a,-x)
        self.W.append(w);self.C.append((j,*S));self.D.append(0)
        return j
    def dup(self,i):return self.add(self.add(i))
    def scalar(self,i,c):
        if not c:return self.add()
        a=self.dup(i)
        for b in bin(abs(c))[3:]:
            b0=self.dup(a);a=self.add(self.add(a,b0))
            if b=='1':a=self.add(self.add(a,i))
        return self.add(a) if c<0 else a
    def literal(self):
        W,E,C,D=self.W,self.E,self.C,self.D
        m=len(W);assert m==self.n+len(C)
        assert all(j==i+self.n and max((0,*z))<=j for i,(j,*z) in enumerate(C))
        A=E+[(i,m+j) for j,a in enumerate(C) for i in a]
        assert len(set(tuple(sorted(t)) for t in A))==len(A)
        assert set(i for t in A for i in t)==set(range(m+len(C)))
        for c in C:
            L={}
            for i in c:
                for a,x in W[i].items():add(L,a,x)
            assert not L
        assert all(d in (0,1,'X') for d in D)
        Z=[len(W)+len(C),len(D)-D.count('X')+len(C),D.count('X')]
        assert Z[0]==Z[1]+Z[2]
        return A,Z
    def expression(self,bits):
        W,E,C,D=self.W,self.E,self.C,self.D
        A,Z=self.literal()
        N=len(W)+len(C);R=[{}for _ in range(N)]
        for a,b in A:R[a][b]=R[b][a]=1
        z=iter(bits)
        for i,d in enumerate(D):
            d=next(z) if d=='X' else d
            if d:R[i][i]=d
        assert next(z,None) is None
        P=[{}for _ in range(self.n)]
        for i in range(len(W)):
            for j,d in R[i].items():
                if j>=len(W):continue
                for a,u in W[i].items():
                    for b,v in W[j].items():add(P[a],b,u*d*v)
        return R,P

def encode(C,vec):
    P=Program(len(C))
    for j in range(len(C)):
        P.D[j]=C[j].get(j,0)%2
        for i in range(j,len(C)):
            c=C[j].get(i,0)
            if i==j:c=(c-P.D[j])//2
            if c:P.E.append((j,P.scalar(i,c)))
    for v in vec:
        w=[P.scalar(i,-c) for i,c in v.items() if c]
        P.D[P.add(*w)]='X'
    for i in range(len(C)):
        if not any(i in T for T in P.E+P.C):P.add(i)
    return P
def adj(C,vec,b):
    D=[r.copy() for r in C]
    for v,x in zip(vec,b):
        if x:
            for i,j in product(v,repeat=2):add(D[i],j,v[i]*v[j])
    return D
def new(n,m):
    C=[{}for _ in range(n)]
    for i in range(n):
        for j in range(i,n):
            q=rng.randrange(-7,8)
            if q:C[i][j]=C[j][i]=q
    V=[{i:rng.choice((-2,-1,1,2)) for i in range(n) if rng.random()<.66} for j in range(m)]
    return C,V

def prog(blocks,primes):
    n=len(blocks[0][0])+sum(2*len(C) for C,_ in blocks[1:])
    C=[{}for _ in range(n)];X=[];off=0;z=1
    for p in primes:z*=p
    for j,(A,V) in enumerate(blocks):
        d=len(A)
        for a in range(d):
            for b,c in A[a].items():C[off+a][off+b]=c*(1 if j else z*z)
        X.extend({off+i:c*(1 if j else z) for i,c in v.items()} for v in V)
        if j:
            for a in range(d):
                b=off+d+a;a=off+a
                C[a][b]=C[b][a]=primes[j-1]
        off+=d*(2 if j else 1)
    return C,X

fields=(0,2,3,5,7,11)
for trial in range(10):
    primes=(2,3,7)
    B=[new(rng.randrange(1,4),rng.randrange(1,3)) for p in (0,*primes)]
    C,V=prog(B,primes);P=encode(C,V);args=list(product((0,1),repeat=len(V)))
    for p in fields:
        expected=0
        for j,(A,T) in enumerate(B):
            if (j==0 and p not in primes) or (j>0 and p==primes[j-1]):
                expected+=min(rank(adj(A,T,b),p) for b in product((0,1),repeat=len(T)))
            elif j:expected+=2*len(A)
        best=len(C)
        for x in args:
            M,S=P.expression(x)
            assert equal(S,adj(C,V,x))
            rr=rank(S,p);best=min(best,rr)
            R['prime_selector_residual_rank_checks']+=1
        assert expected==best
        for x in (args[0],args[-1],rng.choice(args)):
            M,S=P.expression(x)
            assert rank(M,p)==2*len(P.C)+rank(S,p)
            R['generic_literal_hyperbolic_rank_checks']+=1

# Fixture for exact count of the specialized O(f) guard program and doubled F399 coordinates.
for m,f,k in ((3,2,1),(4,3,2),(5,2,3)):
    assert m>=3
    N=2*f;n=k*m+2*N;P=Program(n)
    structure=[];C0=[{} for _ in range(n)]
    for h in range(k):
        start=h*m
        V=tuple(tuple(sorted((i,(i+1)%m,(i+2)%m))) for i in range(m))
        pairs=[(a,b,i) for i,S in enumerate(V) for a,b in combinations(S,2)]
        w=[]
        for i in range(start,start+m):
            b=P.dup(i);w.append(P.add(P.add(i,b)))
        for a in w:P.D[a]=1
        for S in V:P.D[P.add(*(w[i] for i in S))]='X'
        for a,b,i in pairs:P.D[P.add(w[a],w[b])]='X'
        for a,b,i in pairs:
            P.E.append((w[a],P.add(w[b])))
            add(C0[start+a],start+b,-4);add(C0[start+b],start+a,-4)
        for a,i in enumerate(w):
            for _ in range(3):P.E.append((i,P.add(i)))
            add(C0[start+a],start+a,-20)
        structure.extend(tuple(start+i for i in S)for S in V)
        structure.extend((start+a,start+b)for a,b,_ in pairs)
    s=k*m
    H=list((s+i,s+f+i)for i in range(f))+list((s+i,s+i+1)for i in range(f-1))
    for a,b in H:P.E.append((a,b));C0[a][b]=C0[b][a]=1
    for i in range(N):
        a,b=s+i,s+N+i;P.D[a]='X'
        for _ in range(2):P.E.append((a,P.add(b)))
        C0[a][b]=C0[b][a]=-2
    A,Z=P.literal();assert len(P.C)==14*k*m+2*N and Z[2]==4*k*m+N
    assert 2*Z[1]+7*Z[2]==78*k*m+17*N
    for t in range(25):
        x=tuple(rng.randrange(2) for _ in range(Z[2]))
        M,S=P.expression(x)
        D=[r.copy() for r in C0]
        for a,b in zip(x[N:],structure):
            if a:
                for i,j in product(b,repeat=2):add(D[i],j,4)
        for j,a in enumerate(x[:N]):
            if a:add(D[s+j],s+j,1)
        assert equal(S,D)
        for p in fields:
            z=rank(S,p);w=rank(M,p)
            assert w==2*len(P.C)+z
            if p==2:assert z==rank([{i-s:a for i,a in D[j].items() if s<=i<s+N} for j in range(s,s+N)],p)
            else:assert z==2*N+rank([{i:a for i,a in D[j].items() if i<s} for j in range(s)],p)
            R['specialized_unified_guard_rank_checks']+=1
    R['literal_guard_mode_counts']+=1
Q={'status':'PASS',**R}
print(json.dumps(Q,indent=2))
Path(__file__).with_name('result.json').write_text(json.dumps(Q,indent=2)+'\n')

