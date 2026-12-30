import bisect, collections, itertools, json, math, random
C=collections.Counter();rng=random.Random(2612291636);ID=itertools.count()
def check(x,k):
    assert x,k
    C[k]+=1

class Range:
    def __init__(self,Q):
        seq=sorted(Q.items());self.root=self.build(seq)
    @classmethod
    def build(cls,A):
        if not A:return None
        Z=sorted((k[1],w) for k,w in A);prefix=[0]
        for z,w in Z:prefix.append(prefix[-1]+w)
        ans=(A[0][0],A[-1][0],[z for z,w in Z],prefix,None,None)
        if len(A)==1:return ans
        m=len(A)//2
        return ans[:4]+(cls.build(A[:m]),cls.build(A[m:]))
    def query(self,l,r,z):
        def go(node):
            if not node:return 0
            a,b,Z,P,L,R=node
            if (l is not None and b<=l) or a>r:return 0
            if (l is None or a>l) and b<=r:return P[bisect.bisect_right(Z,z)]
            return go(L)+go(R)
        return go(self.root)

class Context:
    def __init__(self):self.W={};self.Q={};self.range=Range({})
    def value(self,t):return self.W.get(t.id,0) if t else 0
    def made(self,t):
        if t.a is not None:
            self.W[t.id]=self.value(t.a)+self.value(t.b)+self.range.query(t.a.last,t.b.first,t.b.first[1])
            C['physical_weight_creations']+=1
    def covered(self,red):
        s=red.s if red else None
        return self.value(s)+self.range.query(None,s.first,s.first[1]) if s else 0
    def delta(self,red,q,d):
        touched={};u=red
        while u:
            s=u.s
            if s and s.first<q<=s.last:
                P=[];t=s
                while t.a:
                    P.append(t)
                    if t.a.last<q<=t.b.first:
                        if q[1]<=t.b.first[1]:
                            for v in P:touched[v.id]=v
                        break
                    if q<=t.a.last:t=t.a
                    else:t=t.b
                else:raise AssertionError('missing internal gap')
            if q==u.k:break
            u=u.l if q<u.k else u.r
        for i in touched:self.W[i]=self.W.get(i,0)+d
        C['blue_delta_unique_physical_nodes']+=len(touched);C['blue_changes']+=1
        self.Q[q]=self.Q.get(q,0)+d
        if self.Q[q]==0:del self.Q[q]
    def replace(self,red,Q):
        old=dict(self.Q)
        for k in sorted(set(old)|set(Q)):
            d=Q.get(k,0)-old.get(k,0)
            if d:self.delta(red,k,d)
        check(self.Q=={k:w for k,w in Q.items() if w},'blue_batch_exact');self.range=Range(self.Q)

class Rope:
    def __init__(self,a,b,k=None):
        self.id=next(ID);self.a=a;self.b=b;self.k=k
        if k is not None:self.first=self.last=k;self.h=1;self.n=1
        else:self.first=a.first;self.last=b.last;self.h=max(a.h,b.h)+1;self.n=a.n+b.n
        C['physical_rope_nodes']+=1

def H(t):return t.h if t else 0
def leaf(k):return Rope(None,None,k)
def node(a,b,c):
    assert a and b and a.last<b.first and a.last[1]>b.first[1]
    t=Rope(a,b)
    if c:c.made(t)
    return t

def balance(a,b,c):
    if H(a)>H(b)+1:
        l,r=a.a,a.b
        if H(l)>=H(r):return node(l,node(r,b,c),c)
        return node(node(l,r.a,c),node(r.b,b,c),c)
    if H(b)>H(a)+1:
        l,r=b.a,b.b
        if H(r)>=H(l):return node(node(a,l,c),r,c)
        return node(node(a,l.a,c),node(l.b,r,c),c)
    return node(a,b,c)
def join(a,b,c):
    if a is None:return b
    if b is None:return a
    if a.h>b.h+1:return balance(a.a,join(a.b,b,c),c)
    if b.h>a.h+1:return balance(join(a,b.a,c),b.b,c)
    return node(a,b,c)
def prefix(a,z,c):
    if not a or a.first[1]<=z:return None
    if a.last[1]>z:return a
    return join(prefix(a.a,z,c),prefix(a.b,z,c),c)
def merge(a,b,c):
    if not b:return a
    return join(prefix(a,b.first[1],c),b,c)

class Red:
    def __init__(self,k,m,l,r,c):
        self.k=k;self.m=m;self.l=l;self.r=r;self.h=1+max(H(l),H(r));self.id=next(ID)
        self.s=merge(merge(l.s if l else None,leaf(k),c),r.s if r else None,c)
        C['physical_red_nodes']+=1

def rm(k,m,l,r,c):return Red(k,m,l,r,c)
def rb(k,m,l,r,c):
    if H(l)>H(r)+1:
        if H(l.l)>=H(l.r):return rm(l.k,l.m,l.l,rm(k,m,l.r,r,c),c)
        a=l.r;return rm(a.k,a.m,rm(l.k,l.m,l.l,a.l,c),rm(k,m,a.r,r,c),c)
    if H(r)>H(l)+1:
        if H(r.r)>=H(r.l):return rm(r.k,r.m,rm(k,m,l,r.l,c),r.r,c)
        a=r.l;return rm(a.k,a.m,rm(k,m,l,a.l,c),rm(r.k,r.m,a.r,r.r,c),c)
    return rm(k,m,l,r,c)
def redadd(t,k,d,c=None):
    if not t:
        assert d>0
        return rm(k,d,None,None,c)
    if k<t.k:return rb(t.k,t.m,redadd(t.l,k,d,c),t.r,c)
    if k>t.k:return rb(t.k,t.m,t.l,redadd(t.r,k,d,c),c)
    m=t.m+d;assert m>=0
    if m:return rm(k,m,t.l,t.r,c)
    if not t.l:return t.r
    if not t.r:return t.l
    a=t.r
    while a.l:a=a.l
    return rb(a.k,a.m,t.l,redadd(t.r,a.k,-a.m,c),c)

def brute_records(keys):
    best=None;out=[]
    for k in sorted(keys,reverse=True):
        if best is None or k[1]>best:out.append(k);best=k[1]
    return out[::-1]
def validate(red,ctx,expected):
    ropememo={};redmemo={}
    def rope(t):
        if not t:return []
        if t.id in ropememo:return ropememo[t.id]
        if t.k is not None:A=[t.k];check(t.h==1 and t.n==1,'rope_leaf')
        else:
            L=rope(t.a);R=rope(t.b);A=L+R
            check(abs(H(t.a)-H(t.b))<=1 and t.h==1+max(H(t.a),H(t.b)),'actual_rope_avl_balance')
            check(L[-1]<R[0] and L[-1][1]>R[0][1],'rope_strict_records')
        check(t.first==A[0] and t.last==A[-1] and t.n==len(A),'rope_metadata')
        expectedw=sum(w for a,b in zip(A,A[1:]) for q,w in ctx.Q.items() if a<q<=b and q[1]<=b[1])
        check(ctx.value(t)==expectedw,'every_reachable_physical_gap_weight')
        ropememo[t.id]=A;return A
    def bst(t):
        if not t:return {}
        L=bst(t.l);R=bst(t.r)
        check(abs(H(t.l)-H(t.r))<=1 and t.h==1+max(H(t.l),H(t.r)),'actual_red_avl_balance')
        check(t.m>0 and all(k<t.k for k in L) and all(k>t.k for k in R),'red_bst_order_counts')
        D={**L,t.k:t.m,**R};check(rope(t.s)==brute_records(D),'every_red_node_exact_staircase');return D
    check(bst(red)==dict(expected),'literal_red_multiset')
    brute=sum(w for q,w in ctx.Q.items() if any(k>=q and k[1]>=q[1] for k in expected))
    # Independently use true coordinate comparison instead of the total key test.
    true=sum(w for q,w in ctx.Q.items() if any(k[0]>=q[0] and k[1]>=q[1] for k in expected))
    check(true==brute==ctx.covered(red),'literal_planar_coverage')

def local_maxima(P):
    # True descending sweep with compressed y ranks and prefix max on reversed ranks.
    ys=sorted({p[1] for p in P},reverse=True);rank={y:i+1 for i,y in enumerate(ys)};F=[None]*(len(ys)+1);Q={}
    for p,w in sorted(P.items(),reverse=True):
        j=rank[p[1]];best=None;l=j
        while l:
            if F[l] is not None:best=F[l] if best is None else max(best,F[l])
            l-=l&-l
        if best is None or best<p[2]:Q[p[1:]]=Q.get(p[1:],0)+w
        while j<len(F):F[j]=p[2] if F[j] is None else max(F[j],p[2]);j+=j&-j
    direct=collections.Counter()
    for p,w in P.items():
        if not any(x!=p and all(a>=b for a,b in zip(x,p)) for x in P):direct[p[1:]]+=w
    Q={k:w for k,w in Q.items() if w};check(Q=={k:w for k,w in direct.items() if w},'literal_local_skyline_sweep');return Q

class Phase:
    def __init__(self,P):
        self.P=dict(P);self.B=max(1,math.isqrt(max(1,len(P)))+1);A=sorted(P);self.cuts=A[self.B::self.B];self.S=[{} for _ in range(len(self.cuts)+1)]
        for p,w in P.items():self.S[bisect.bisect_right(self.cuts,p)][p]=w
        self.R=[None]*len(self.S);self.Q=[Context() for _ in self.S];r=None
        for i in reversed(range(len(self.S))):
            self.R[i]=r
            for p in sorted(self.S[i]):r=redadd(r,p[1:],1)
        for i in range(len(self.S)):self.Q[i].replace(self.R[i],local_maxima(self.S[i]))
        C['actual_epoch_builds']+=1
    def change(self,p,w):
        i=bisect.bisect_right(self.cuts,p)
        if w is None:del self.P[p];del self.S[i][p];d=-1
        else:self.P[p]=w;self.S[i][p]=w;d=1
        for j in range(i):self.R[j]=redadd(self.R[j],p[1:],d,self.Q[j]);C['actual_suffix_red_updates']+=1
        self.Q[i].replace(self.R[i],local_maxima(self.S[i]));C['actual_global_updates']+=1
    def audit(self):
        ans=0
        for i,S in enumerate(self.S):
            exp=collections.Counter(p[1:] for T in self.S[i+1:] for p in T)
            validate(self.R[i],self.Q[i],exp)
            check(self.Q[i].Q==local_maxima(S),'current_blue_set_exact')
            ans+=sum(self.Q[i].Q.values())-self.Q[i].covered(self.R[i])
        direct=sum(w for p,w in self.P.items() if not any(x!=p and all(a>=b for a,b in zip(x,p)) for x in self.P))
        check(ans==direct,'whole_3d_skyline_weight')

# Standalone persistent red-blue sequences including negative and zero weights.
for trial in range(60):
    R=None;Q=Context();D=collections.Counter()
    for k in range(75):
        if rng.random()<.58:
            if D and rng.random()<.43:x=rng.choice(sorted(D));d=-1
            else:x=(rng.randrange(-5,6),rng.randrange(-5,6));d=1
            R=redadd(R,x,d,Q);D[x]+=d
            if not D[x]:del D[x]
        else:
            q=(rng.randrange(-5,6),rng.randrange(-5,6));dd=rng.choice([-3,-2,-1,1,2,3]);Q.delta(R,q,dd);Q.range=Range(Q.Q)
        validate(R,Q,D)
# Real phases; count and signed-weight modes, lexicographic ties.
for trial in range(52):
    P={}
    for _ in range(rng.randrange(1,60)):
        p=tuple(rng.randrange(-4,7) for _ in range(3));P[p]=1 if trial%2 else rng.randrange(-8,10)
    for epoch in range(4):
        ph=Phase(P);ph.audit()
        for j in range(ph.B):
            if P and rng.random()<.44:p=rng.choice(sorted(P));w=None;P.pop(p)
            else:
                while True:
                    p=tuple(rng.randrange(-4,7) for _ in range(3))
                    if p not in P:break
                w=1 if trial%2 else rng.randrange(-8,10);P[p]=w
            ph.change(p,w);ph.audit()
        check(ph.P==P,'epoch_preserves_points')
# Deliberate many exposed staircase records and shared persistent red suffix versions.
P={(i,i,100-i):1 for i in range(80)};P.update({(200+j,40,120+j):1 for j in range(3)})
ph=Phase(P);ph.audit()
for p in [(202,40,122),(201,40,121),(200,40,120)]:ph.change(p,None);ph.audit()
print(json.dumps({'checks':dict(sorted(C.items())),'total_checks':sum(C.values())},sort_keys=True,indent=2))
