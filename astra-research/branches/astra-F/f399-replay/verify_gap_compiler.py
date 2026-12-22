from collections import Counter, defaultdict
from itertools import product, combinations
from fractions import Fraction
from pathlib import Path
import json, random

rng=random.Random(399)
C=Counter()

def failures(F,z):
    return sum(sum(z[i] for i in c)!=1 for c in F)

def equality7(a,b,c,base):
    d,e,f,g,h=range(base,base+5)
    return [(a,d,e),(b,e,g),(c,g,h),(d,e,f),(f,g,h),(d,f,h)]

for q in product((0,1), repeat=3):
    sat=[]
    for z in product((0,1),repeat=5):
        if not failures(equality7(0,1,2,3),q+z):sat.append(z)
        C['equality_verifier_assignments']+=1
    assert bool(sat)==(q[0]==q[1]==q[2])
    if sat:
        z=(1,0,0,1,0) if not q[0] else (0,0,1,0,0)
        assert tuple(z) in sat

def source(n):
    assert (5*n)%3==0
    while True:
        t=[i for i in range(n) for _ in range(5)];rng.shuffle(t)
        if all(len(set(t[i:i+3]))==3 for i in range(0,len(t),3)):
            return [tuple((i,rng.randrange(2)) for i in t[j:j+3]) for j in range(0,len(t),3)]

def first(n,G):
    z=range(6*n+6*len(G));F=[];OR=[]
    # 5 slots per original: x+, x-, T, a, b and c make 6 in all.
    for i in range(n):
        X,Y,T,a,b,c=z[6*i:6*i+6]
        F.extend([(T,a,b),(T,b,c),(T,a,c),(X,Y,a)])
    for k,g in enumerate(G):
        a,b,c,l,m,o=z[6*n+6*k:6*n+6*k+6];q=(a,b,c);s=(l,m,o)
        comp=tuple(6*i+1-sign for i,sign in g)
        F.append(q);F.extend(zip(q,comp,s));OR.append((q,s,comp))
    assert len(F)==4*(len(G)+n)
    assert all(len(set(c))==3 for c in F)
    assert max(Counter(i for c in F for i in c).values())<=6
    return F,len(z),OR

def first_extension(n,OR,u):
    z=list(v for x in u for v in (x,1-x,1,0,0,0))
    for q,s,comp in OR:
        t=next((i for i,j in enumerate(comp) if z[j]==0),None)
        for i,j in enumerate(comp):z.append(int(t==i))
        for i,j in enumerate(comp):z.append(max(0,1-int(t==i)-z[j]))
    return z

def bad_source(G,z):
    return sum(not any(z[i]==(1-sign) for i,sign in g) for g in G)

def cube(F,k):
    H=[];slots=[[] for _ in range(k)]
    n=0
    for _ in range(3):
        for c in F:
            H.append((n,n+1,n+2))
            for i,j in enumerate(c):slots[j].append(n+i)
            n+=3
    links=[];cleanup=[]
    for L in slots:
        assert len(L)%3==0 and len(L)>=3
        carries=[]
        for i,j in zip(L,L[1:]+L[:1]):
            a,b,s=range(n,n+3);n+=3
            H.extend([(i,a,b),(j,a,b),(s,a,b)])
            links.append((i,a,b,s));carries.append(s)
        for k in range(0,len(carries),3):
            a,b,c=carries[k:k+3]
            for _ in range(2):
                H.extend(equality7(a,b,c,n));cleanup.append((a,n));n+=5
    assert len(H)==66*len(F)==n
    assert all(len(set(c))==3 for c in H)
    assert Counter(j for c in H for j in c)=={j:3 for j in range(n)}
    return H,slots,links,cleanup

def cube_extension(slots,links,cleanup,z,n):
    t=[None]*n
    for j,L in enumerate(slots):
        for i in L:t[i]=z[j]
    for i,a,b,s in links:t[a],t[b],t[s]=1-t[i],0,t[i]
    for i,j in cleanup:t[j:j+5]=(1,0,0,1,0) if not t[i] else (0,0,1,0,0)
    assert None not in t
    return t

for trial in range(20):
    n=(3,6,9)[trial%3];G=source(n)
    F,d,OR=first(n,G)
    H,slots,links,cleanup=cube(F,d)
    C['cubic_clauses_compiled']+=len(H)
    for j in range(10):
        u=[rng.randrange(2) for _ in range(n)]
        z=first_extension(n,OR,u)
        assert failures(F,z)==bad_source(G,u)
        t=cube_extension(slots,links,cleanup,z,len(H))
        assert failures(H,t)==3*failures(F,z)
        if j%2==0:
            t=tuple((a^(rng.randrange(5)==0)) for a in t)
        else:
            t=tuple(rng.randrange(2) for _ in t)
        r=[t[L[0]] for L in slots]
        assert bad_source(G,r[::6][:n])<=5*failures(F,r)
        assert failures(F,r)<=6*failures(H,t)
        C['gap_rounding_profiles']+=1

def sparse_rank(rows,p):
    basis={}
    for row in rows:
        H={j:(a%p if p else Fraction(a)) for j,a in row.items() if (a%p if p else a)}
        while H:
            j=min(H);a=H[j]
            if j not in basis:
                b=pow(a,-1,p) if p else 1/a
                basis[j]={k:((x*b)%p if p else x*b) for k,x in H.items()};break
            for k,b in basis[j].items():
                q=H.get(k,0)-a*b
                if p:q%=p
                if q:H[k]=q
                else:H.pop(k,None)
    return len(basis)

def graph_instance(H):
    n=len(H)
    v=[tuple(a for a in range(n) if i in H[a]) for i in range(n)];assert all(len(a)==3 for a in v)
    pairs=[]
    for i in range(n):pairs.extend((a,b,i) for a,b in combinations(v[i],2))
    assert len(pairs)==3*n
    W=[{i:1} for i in range(n)]
    U=[];L=[];B=[]
    def create(*idx):
        j=len(W);assert len(set(idx))==len(idx)
        W.append(dict((i,-1) for i in idx));U.append((j,*idx))
        return j
    B.extend(create(*s) for s in v)
    B.extend(create(a,b) for a,b,_ in pairs)
    for a,b,_ in pairs:L.append((a,create(b)))
    for a in range(n):
        for _ in range(3):L.append((a,create(a)))
    left=len(W);assert left==11*n and len(U)==10*n
    assert len(B)==4*n and len(L)==6*n and 7*len(B)+2*(left+len(U)-len(B))==62*n
    assert all(e[0]==j+n and all(i<n for i in e[1:]) for j,e in enumerate(U))
    for e in U:
        q=Counter()
        for i in e:q.update(W[i])
        assert all(x==0 for x in q.values())
    edges=L+[(i,left+j) for j,e in enumerate(U) for i in e]
    assert len({tuple(sorted(x)) for x in edges})==len(edges)
    assert set(i for e in edges for i in e)==set(range(left+len(U)))
    E=[(0,1),(0,4),(0,5),(1,3),(1,5),(2,4),(4,5),(5,6)]
    offsets=[];T=[];modes=0
    for i in range(left+len(U)):
        if i in B:
            T.extend((modes+a,modes+b) for a,b in E)
            offsets.append(tuple(modes+j for j in range(4)));modes+=7
        else:
            if i<n:T.append((modes,modes+1))
            offsets.append((modes,modes+1));modes+=2
    for a,b in edges:T.extend((i,j) for i in offsets[a] for j in offsets[b])
    assert modes==62*n and len({tuple(sorted(x)) for x in T})==len(T)
    assert set(i for e in T for i in e)==set(range(62*n))
    C['literal_tensor_supports']+=1;C['literal_tensor_modes']+=modes;C['literal_tensor_edges']+=len(T)
    return n,v,pairs,W,edges,B

def replay(H,assignments):
    n,v,pairs,W,edges,B=graph_instance(H)
    for x,y in assignments(pairs):
        N=len(W)+10*n;D=[{i:1} if i<n else {} for i in range(N)]
        for i,q in zip(B,x+y):
            if q:D[i][i]=q
        for a,b in edges:D[a][b]=D[b][a]=1
        P=[defaultdict(int) for _ in range(n)]
        for a in range(len(W)):
            for b,d in D[a].items():
                if b>=len(W):continue
                for i,u in W[a].items():
                    for j,vv in W[b].items():P[i][j]+=u*d*vv
        S=[defaultdict(int,{i:-5}) for i in range(n)]
        for i,A in enumerate(v):
            for a,b in product(A,repeat=2):S[a][b]+=x[i]
        for (a,b,_),u in zip(pairs,y):
            S[a][b]+=u-1;S[b][a]+=u-1;S[a][a]+=u;S[b][b]+=u
        assert all({i:x for i,x in r.items() if x}=={i:x for i,x in s.items() if x} for r,s in zip(S,P))
        if all(sum(x[i] for i in h)==1 for h in H) and all(t==1-x[i] for (_,_,i),t in zip(pairs,y)):
            assert all(not any(r.values()) for r in P)
            C['satisfying_zero_residual_profiles']+=1
        for p in (0,3,5,7,11):
            rr=sparse_rank(P,p)
            supports=[{a for a,z in r.items() if (z%p if p else z)} for r in P]
            assert max(map(len,supports))<=7
            assert all(supports[a] for a,h in enumerate(H) if sum(x[i] for i in h)!=1)
            assert rr*7>=sum(bool(s) for s in supports)
            assert sparse_rank(D,p)==20*n+rr
            C['exact_full_pivot_rank_checks']+=1
        C['completion_profiles']+=1

for trial in range(12):
    n=(3,4,6,7)[trial%4]
    while True:
        P=[rng.sample(range(n),n) for _ in range(3)]
        if all(len(set(t))==3 for t in zip(*P)):break
    H=list(zip(*P))
    def assignments(pairs):
        B=list(product((0,1),repeat=n))
        for x in B[:16]:
            yield x,tuple(1-x[i] for _,_,i in pairs)
            yield x,tuple(rng.randrange(2) for _ in pairs)
        for i in range(n):
            x=tuple(int(j==i) for j in range(n))
            yield x,tuple(1-x[j] for _,_,j in pairs)
    replay(H,assignments)

# Explicit mutant: parity can falsely satisfy x=(1,1,1) in char 2.
assert (1-3)%2==0
out={'status':'PASS',**C}
print(json.dumps(out,indent=2))
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')

