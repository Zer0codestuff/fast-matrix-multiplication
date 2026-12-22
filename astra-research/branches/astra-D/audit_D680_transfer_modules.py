"""Finite exact replay of D680's novel modules, not a proof of NCL completeness."""
from itertools import product, combinations
import json

n=256
split=16
I={(i,i):1 for i in range(n)}
J={(i,i+1):1 for i in range(n-1)}
JT={(j,i):1 for i,j in J}
J2={(i,i+2):1 for i in range(n-2)}
P={ij:x for ij,x in I.items() if ij!=(0,0)}
Q={ij:x for ij,x in I.items() if ij!=(1,1)}
R={ij:x for ij,x in P.items() if ij!=(1,1)}
M=[P,Q,R,J,JT,J|J2]
rank_expect=[n-1,n-1,n-2,n-1,n-1,n-1]
support_v=(0,17)
support_u=(34,51,68,85)
support_w=(102,119,136,153)

def add(A,B,c,p):
    D=A.copy()
    for ij,v in B.items():
        D[ij]=(D.get(ij,0)+c*v)%p
        if not D[ij]: del D[ij]
    return D

def mul(A,B,p):
    bag={}
    for (j,k),v in B.items(): bag.setdefault(j,[]).append((k,v))
    D={}
    for (i,j),u in A.items():
        for k,v in bag.get(j,[]):
            ij=(i,k)
            D[ij]=(D.get(ij,0)+u*v)%p
            if not D[ij]: del D[ij]
    return D

def rk(A,p):
    B={}
    for (i,j),v in A.items(): B.setdefault(i,{})[j]=v%p
    S={}
    for r in B.values():
        r={j:v for j,v in r.items() if v}
        while r:
            j=min(r);v=r[j]
            if j not in S:
                z=pow(v,-1,p)
                S[j]={l:(w*z)%p for l,w in r.items()}
                break
            for l,w in S[j].items():
                r[l]=(r.get(l,0)-v*w)%p
                if not r[l]: del r[l]
    return len(S)

def flat(A,c):
    return {(i//split,i%split):v for (i,j),v in A.items() if j==c}

def E(d,plus=False):
    return {(i,i):1 for i in range(d)}|({(0,1):1} if plus else {})
G=[]
for t,m in enumerate(M):
    G.append((m,E(n-22-t),E(n-4-t)))
    G.append((E(n-15-t),m,E(n-4-t,True)))
sites=tuple(j for j in range(n) if not any((i,j) in A for i in support_u for row in G for A in row))
assert len(sites)>=3*20
nodes=list(product((0,1),repeat=4))
used=sites[:3*20]
def features(tag,x):
    bits=[(tag>>i)&1 for i in range(4)]
    raw=x+tuple(g*b for g in bits for b in x)
    return {p for j,v in enumerate(raw) if v for p in used[3*j:3*j+3]}
def projective(A):
    if not A: return ()
    z=pow(A[min(A)],-1,p)
    return tuple(sorted((ij,(z*v)%p) for ij,v in A.items()))

out={}
for p in (2,3,5):
    assert [rk(a,p) for a in M]==rank_expect
    profiles=[tuple(rk(a,p) for a in X) for X in G]
    assert len(set(profiles))==12
    assert min(min(x) for x in profiles)>max(n//2+1,(1-1/2)*n)
    for j in range(3): assert len({projective(X[j]) for X in G})==12
    assert not any(set(tuple(x[j] for j in order) for x in profiles)==set(profiles)
                   for order in [(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)])
    assert add(add(P,Q,1,p),R,-1,p)==I
    assert rk(add(P,R,-1,p),p)==rk(add(Q,R,-1,p),p)==1
    assert all(rk(add(A,R,-a,p),p)>=n-2 for A in [P,Q] for a in range(2,p))
    assert mul(J,J,p)==J2 and mul(mul(JT,J,p),mul(JT,J,p),p)==mul(JT,J,p)
    assert add(I,mul(JT,J,p),-1,p)=={(0,0):1}
    for V,r in [(support_v,2),(support_u,4),(support_w,4)]:
        assert rk({(i//split,i%split):1 for i in V},p)==r
    for degree in range(4):
        for exps in product(range(4),repeat=4):
            if sum(exps)!=degree: continue
            assert sum((-1)**sum(x)*int(all(x[j] or not exps[j] for j in range(4))) for x in nodes)==0
    anchors=[{(support_u[0],used[0]):1},G[0][0],G[11][0],J|J2]
    S=[]
    for tag in range(16):
        # The square background never appears among these deployed anchors.
        A0=anchors[tag%4]
        A={ij:x for ij,x in A0.items() if len(A0)==1 or ij[0]<n//2}
        maybe_suppress=min(A) if len(A)==1 else None
        for x in nodes[1:]:
            cols=features(tag,x)
            Z={(i,j):1 for i in support_u for j in cols if (i,j)!=maybe_suppress}
            assert not (A.keys()&Z.keys())
            D=add(A,Z,1,p)
            assert all(rk(flat(D,j),p)>=2 for j in cols)
            assert rk(D,p)<=n//2+1
            qray={(i,j):D.get((i,j),0) for i in support_u for j in used if D.get((i,j),0)}
            S.append(projective(qray))
    assert len(S)==240 and len(set(S))==240 and all(S)
    for x in nodes[1:]:
        assert rk({(i//split,i%split):1 for i in support_w+support_v},p)>=2
    out[str(p)]={'guard_profiles':profiles,'projective_distinct_replayed_stencils':len(S),
                 'flattening_rank_floor_on_nonzero_feature_columns':2,
                 'all_scalar_cube_moments_degree_lt_4_zero':True,
                 'rank_one_guard_difference_identity_verified':True}
print(json.dumps(out,indent=2))
