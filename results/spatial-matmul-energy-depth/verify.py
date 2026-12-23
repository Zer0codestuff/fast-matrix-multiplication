from itertools import product
import json
import random

# Four row-major 2x2 block positions in each factor.
PLAN=(
    ((1,0,0,1),(1,0,0,1),(1,0,0,1)),
    ((0,0,1,1),(1,0,0,0),(0,0,1,-1)),
    ((1,0,0,0),(0,1,0,-1),(0,1,0,1)),
    ((0,0,0,1),(-1,0,1,0),(1,0,1,0)),
    ((1,1,0,0),(0,0,0,1),(-1,1,0,0)),
    ((-1,0,1,0),(1,1,0,0),(0,0,0,1)),
    ((0,1,0,-1),(0,0,1,1),(1,0,0,0)),
)


def combine(coeff,blocks):
    return [sum(c*bi[i] for c,bi in zip(coeff,blocks)) for i in range(len(blocks[0]))]


def split(x,n):
    m=n//2
    return [[x[(i+a*m)*n+j+b*m] for i in range(m) for j in range(m)]
            for a,b in product(range(2),repeat=2)]


def multiply(a,b,n,cap):
    if n==1:
        return [a[0]*b[0]]
    m=n//2
    A=split(a,n)
    B=split(b,n)
    C=[[0]*(m*m) for _ in range(4)]
    for z in range(0,len(PLAN),cap):
        children=[(w,multiply(combine(u,A),combine(v,B),m,cap))
                  for u,v,w in PLAN[z:z+cap]]
        for w,p in children:
            for j in range(4):
                if w[j]:
                    C[j]=[x+w[j]*y for x,y in zip(C[j],p)]
    return [C[(i//m)*2+j//m][(i%m)*m+j%m] for i in range(n) for j in range(n)]


def mesh_route(n,perm):
    # Graph on source and destination rows; color edges into perfect matchings.
    remaining=[list(range(i*n,(i+1)*n)) for i in range(n)]
    intermediate={}
    for c in range(n):
        matched={}
        def place(i,seen):
            for e in remaining[i]:
                j=perm[e]//n
                if j in seen:
                    continue
                seen.add(j)
                if j not in matched or place(matched[j]//n,seen):
                    matched[j]=e
                    return True
            return False
        assert all(place(i,set()) for i in range(n))
        for edge in matched.values():
            intermediate[edge]=c
            remaining[edge//n].remove(edge)
    a=[None]*(n*n)
    b=[None]*(n*n)
    for e,c in intermediate.items():
        a[(e//n)*n+c]=e
    for p,e in enumerate(a):
        b[(perm[e]//n)*n+p%n]=e
    final=[None]*(n*n)
    for e in b:
        final[perm[e]]=e
    assert sorted(final)==list(range(n*n))
    assert all(perm[e]==i for i,e in enumerate(final))


def run():
    rng=random.Random(231223)
    brent=rectangles=routes=0
    for cap,n in product((1,2,4,7),(2,4)):
        bank=[[int(i==j) for i in range(n*n)] for j in range(n*n)]
        for i,j in product(range(n*n),repeat=2):
            out=multiply(bank[i],bank[j],n,cap)
            for k,val in enumerate(out):
                assert val==int(i//n==k//n and i%n==j//n and j%n==k%n)
                brent+=1
    for k in range(40,90):
        b,r=2**k,7**k
        q=(b//8)**2
        t=(r+q-1)//q
        assert r<b**3 and t<b
    for _ in range(15000):
        b=rng.randrange(16,2048)
        s=rng.randrange(b,b*200)
        m=b//8
        d=(s+b-1)//b
        assert m*d*4<=s and (m*d)**2*16<=s*s
        rectangles+=1
    for n in range(1,10):
        for _ in range(50):
            perm=list(range(n*n))
            rng.shuffle(perm)
            mesh_route(n,perm)
            routes+=1
    return dict(exact_integer_brent=brent,rectangle_envelopes=rectangles,
                exact_mesh_permutations=routes,explicit_fixed_seed="Strassen^40")


if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))

