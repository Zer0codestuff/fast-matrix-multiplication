"""Independent SL2(F3) quaternion/coset and reciprocal-lift count replay."""
from itertools import product

I=(1,0,0,1); J=(0,1,2,0); K=(1,1,1,2)
M=(0,1,2,1); N=(1,0,2,1)
def mm(X,Y):return tuple((X[2*i]*Y[j]+X[2*i+1]*Y[2+j])%3 for i,j in product(range(2),repeat=2))
def neg(X):return tuple(-x%3 for x in X)
assert mm(J,J)==mm(K,K)==neg(I) and mm(J,K)==neg(mm(K,J))
S={I,J,K,mm(J,K)}
H=S|{neg(g) for g in S}
G={g for g in product(range(3),repeat=4) if (g[0]*g[3]-g[1]*g[2])%3==1}
assert len(G)==24 and len(H)==8
assert {mm(h,g) for h,g in product(H,repeat=2)}==H
assert M not in H and N not in H and mm((1,0,1,1),M) not in H
assert len(H|{mm(M,h) for h in H}|{mm(N,h) for h in H})==24
print("Q8 generators verified; three left cosets partition the 24 elements")

def setup(poly):
    n=len(poly);q=3**n
    def d(x):return [(x//3**i)%3 for i in range(n)]
    def f(x):return sum((a%3)*3**i for i,a in enumerate(x))
    def add(a,b):return f([x+y for x,y in zip(d(a),d(b))])
    def sc(a,k):return f([x*k for x in d(a)])
    def mul(a,b):
        A,B=d(a),d(b);R=[0]*(2*n-1)
        for i,j in product(range(n),repeat=2):R[i+j]+=A[i]*B[j]
        for i in range(2*n-2,n-1,-1):
            for j in range(n):R[i-n+j]-=R[i]*poly[j]
        return f(R[:n])
    MM=[[mul(i,j) for j in range(q)] for i in range(q)]
    AA=[[add(i,j) for j in range(q)] for i in range(q)]
    inv=[0]+[MM[i].index(1) for i in range(1,q)]
    return q,sc,MM,AA,inv
def test(poly):
    q,sc,MM,AA,inv=setup(poly)
    def ap(g,C,A):return AA[sc(C,g[0])][sc(A,g[1])],AA[sc(C,g[2])][sc(A,g[3])]
    independent=lambda i,j:i!=0 and j!=0 and i not in (j,sc(j,-1))
    seen=set();physical=set();banks=set()
    orbits=totpaths=0
    for C0,A0 in product(range(q),repeat=2):
        if not independent(C0,A0) or (C0,A0) in seen:continue
        orbit={ap(g,C0,A0) for g in G};assert len(orbit)==24
        assert all(independent(*z) for z in orbit)
        orbits+=1
        for h in H:
            C,A=ap(h,C0,A0)
            X=AA[A][sc(C,-1)]
            tile=((C,A),(A,X),(C,X))
            assert len(set(tile))==3 and set(tile)<=orbit and not(set(tile)&seen)
            seen.update(tile)
            c,a,x=inv[C],inv[A],inv[X]
            assert x!=a and c!=a and MM[AA[c][sc(a,-1)]][x]==MM[a][c]
            for b in range(q):
                z=AA[b][sc(MM[c][a],-1)]
                y=AA[MM[a][x]][b]
                assert y==AA[MM[c][x]][z] and b==AA[MM[c][a]][z] and b!=AA[MM[a][a]][b]
                S={(a,b,x),(c,z,x),(c,z,a)}
                assert len(S)==3 and not(physical&S)
                physical.update(S);banks.add((a,b));totpaths+=1
    assert len(seen)==24*orbits==(q-1)*(q-3)
    assert physical=={(a,b,x) for a,b,x in product(range(q),repeat=3) if independent(a,x)}
    leftovers=q**3-len(physical)
    assert leftovers==q*(4*q-3)
    R=5*totpaths+2*len(banks)+2*leftovers
    ub=(5*q**3+10*q*q)//3-3*q
    assert R<=ub and len(banks)<=q*(q-1)
    print(q,orbits,totpaths,len(banks),leftovers,R,ub)
for poly in ((2,),(1,0),(2,2,0)):
    test(poly)
