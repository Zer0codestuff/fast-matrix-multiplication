from itertools import product,combinations

def mul(a,b):
    v=0
    while b:
        if b&1:v^=a
        a<<=1;b>>=1
    return v
N=0
for n in range(2,13):
    base=(1,)+(0,)*(n-1)
    def f(S):return tuple(1 if i==0 else 2 if i in S else 0 for i in range(n))
    tapes={S:f(S) for k in range(3)for S in combinations(range(1,n),k)}
    assert len(tapes)==n*(n-1)//2+1
    for i,j in combinations(range(n),2):
        terms=[(2,tapes[()]),(2,tapes[(j,)])] if i==0 else [(1,tapes[S])for S in [(),(i,),(j,),(i,j)]]
        for a,b in product(range(n),repeat=2):
            u=0
            for w,g in terms:u^=mul(w,mul(g[a],g[b]))
            v=(4 if (a,b) in ((i,j),(j,i)) else 0) ^ (8 if i==0 and a==b==j else 0)
            assert u==v
            N+=1
print("literal Laurent polynomials",N)
def rowrank(A):
    B={}
    for x in A:
        while x:
            t=x.bit_length()-1
            if t not in B:B[t]=x;break
            x^=B[t]
    return len(B)
N=0
for n in range(2,6):
    e=list(combinations(range(n),2))
    for z in range(1,1<<len(e)):
        A=[0]*n
        for p,(i,j) in enumerate(e):
            if z>>p&1:A[i]^=1<<j;A[j]^=1<<i
        assert rowrank(A)>=2
        N+=1
print("nonzero finite alternating slices",N)
f={(0,j)for j in range(3)} | {(i,1)for i in range(3)}
g={(1,j)for j in range(3)} | {(i,0)for i in range(3)}
assert {(2,1),(0,2)} <= f-g and {(2,0),(1,2)} <= g-f
print("one-column derivative group entries",4)
