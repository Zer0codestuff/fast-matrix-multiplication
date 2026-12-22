"""Finite conditional check of the unequal orbit normalizations over F3."""
from itertools import product
p=3;L=5;q=p**L;M=q-1
lo=(1,2,0,0,0)
def unpack(v):return [(v//p**i)%p for i in range(L)]
D=[unpack(v) for v in range(q)]
def pack(xs):return sum((x%p)*p**i for i,x in enumerate(xs))
def mul(a,b):
    v=[0]*(2*L-1)
    for i,j in product(range(L),repeat=2):v[i+j]+=D[a][i]*D[b][j]
    for i in range(2*L-2,L-1,-1):
        for j,c in enumerate(lo):v[i-L+j]-=v[i]*c
    return pack(v[:L])
MT=[[mul(a,b) for b in range(q)] for a in range(q)]
assert all(len(set(MT[a]))==q for a in range(1,q))
P=[[1]*q for a in range(q)]
for a in range(q):
    for j in range(1,q):P[a][j]=MT[a][P[a][j-1]]
T=[pack([sum(D[P[u][p**j]][i] for j in range(L)) for i in range(L)]) for u in range(q)]
assert max(T)<p
O=[{p**j*z%M for j in range(L)} for z in (0,2,4)]
A=[min(Z) for Z in O]
assert not any(x&y for i,x in enumerate(O) for y in O[i+1:])
C=[(L*L//len(Z))%p for Z in O]
assert C==[1,2,2]
for a,b in product(range(len(A)),repeat=2):
    cnt={}
    for i,j in product(range(L),repeat=2):
        k=(p**i*A[a]-p**j*A[b])%M
        cnt[k]=(cnt.get(k,0)+1)%p
    assert cnt.get(0,0)==(C[a] if a==b else 0)
    assert all(not e%2 for e in cnt)
    for u in range(1,q):
        direct=T[P[u][A[a]]]*T[P[u][(-A[b])%M]]*pow(C[a],-1,p)%p
        exp=pack([sum(z*D[P[u][e]][k] for e,z in cnt.items())*pow(C[a],-1,p) for k in range(L)])
        assert direct==exp
print(f"F_{q}, trace degree {L}, exponents {A}, orbit sizes {[len(Z) for Z in O]}, diagonal trace constants {C}, normalized matched constants 1; {len(A)**2*(q-1)} exact identities")
