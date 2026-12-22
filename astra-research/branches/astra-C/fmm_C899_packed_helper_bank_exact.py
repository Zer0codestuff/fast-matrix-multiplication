"""Finite QA for two disjoint helper bases and the literal relative-label gate bank."""
from pathlib import Path
from itertools import product
from random import Random
src=Path(__file__).with_name("fmm_C898_polynomial_private_exact.py")
exec(src.read_text().split("\nrun(4,1,7)")[0])

def info_bases(L,a,w):
    q=1<<L;M,I,P=field(L);D=digits(L,a,w);d=len(D)
    V=[[P[y][j] for j in D] for y in range(q)]
    rng=Random(L+w)
    for it in range(50):
        order=list(range(q));rng.shuffle(order)
        h0=[order[i] for i in pivot([V[j] for j in order],M,I)]
        rem=[j for j in order if j not in set(h0)]
        h1=[rem[i] for i in pivot([V[j] for j in rem],M,I)]
        if len(h0)==len(h1)==len(D):break
    else: raise RuntimeError("no packed bases in this finite scout")
    assert set(h0).isdisjoint(h1)
    return M,I,P,D,h0,h1

def routing(M,I,P,D,T,S):
    # Matrix inverse on helper evaluations, verified after elimination.
    d=len(D)
    B=[[P[s][j] for j in D]+[int(i==k) for k in range(d)] for i,s in enumerate(S)]
    for j in range(d):
        h=next(i for i in range(j,d) if B[i][j]);B[j],B[h]=B[h],B[j]
        B[j]=[M[z][I[B[j][j]]] for z in B[j]]
        for k in range(d):
            if k!=j and B[k][j]:
                z=B[k][j];B[k]=[p^M[z][r] for p,r in zip(B[k],B[j])]
    Inv=[v[d:] for v in B]
    assert all(B[j][:d]==[int(i==j) for i in range(d)] for j in range(d))
    def dot(X,Y):
        x=0
        for a,b in zip(X,Y):x^=M[a][b]
        return x
    R={}
    for i in T:
        u=[P[i][j] for j in D]
        g=[dot(u,[v[c] for v in Inv]) for c in range(d)]
        assert all(dot(g,[P[s][j] for s in S])==P[i][j] for j in D)
        R[i]={i:1}
        R[i].update({s:x for s,x in zip(S,g) if x})
    return R

def test(L,a,w):
    q=1<<L;n=2*q;s=(1<<a)-1
    M,I,P,D,H0,H1=info_bases(L,a,w)
    Ts=[[y for y in range(q) if y not in set(H0)],H0]
    Gs=[list(range(q)),H0+H1]
    Rs=[routing(M,I,P,D,T,H) for T,H in zip(Ts,[H0,H1])]
    for T,G,R in zip(Ts,Gs,Rs):
        for i,k in product(T,repeat=2):
            for p,r in product(range(w),repeat=2):
                v=0
                for t,z in R[i].items():
                    if t!=k:
                        val=M[P[t^k][p*s]][P[t^k][(-r*s)%(q-1)]]
                        v^=M[z][val]
                assert v==int(i==k and p==r)
    # Embed binary field labels by the even weight code of dimension L.
    lift=lambda x:x|((x.bit_count()&1)<<L)
    C=[lift(x) for x in range(q)]
    bank={};uses=0
    # All good differences of this tiny code, but no claim about asymptotic bank density.
    for t in range(n):
        S={c for c in C[1:] if not c&t}
        if S:continue
        H=[t&c for c in C];assert len(set(H))==q
        visited=set()
        for a0 in range(n):
            if a0 in visited:continue
            RR=[a0^x for x in H];CC=[x^t for x in RR]
            assert not set(RR)&visited;visited.update(RR)
            for T,G in zip(Ts,Gs):
                for i,j in product(T,repeat=2):
                    if i==j:continue
                    c=C[i^j];x,y=RR[i],CC[j];z=x^y
                    assert c&z==0
                    for y0 in G:
                        ui,uj=y0^i,y0^j
                        if not ui or not uj:continue
                        key=(x,y,c,ui)
                        factors=(tuple(P[ui][p*s] for p in range(w)),
                                 tuple(P[uj][(-r*s)%(q-1)] for r in range(w)))
                        if key in bank:assert bank[key]==factors
                        bank[key]=factors;uses+=1
        assert len(visited)==n
    bound=n*q*sum(n>>c.bit_count() for c in C[1:])
    assert len(bank)<=bound
    print(f"q={q} width={w} d={len(D)}: disjoint helper ranks {len(H0)}/{len(H1)}, private {sum(map(len,Gs))}, exact both diagonal tapes, physical-key union {len(bank)} / {uses} uses / bound {bound}")

test(4,2,2)
test(6,3,3)
