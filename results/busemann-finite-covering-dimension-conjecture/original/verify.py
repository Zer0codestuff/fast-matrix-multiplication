"""Finite exact sanity checks only; see README for the universal proof."""
import itertools, json
from collections import defaultdict

checks = defaultdict(int)
def check(name, condition):
    assert condition, name
    checks[name] += 1

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def mul(k,a): return tuple(k*x for x in a)
def sq(a): return sum(x*x for x in a)

# Points are integer coordinates in Euclidean space, all identities checked
# on the doubled coordinate lattice, where midpoint is exactly c+p.
for d in (1,2,3):
    grid=list(itertools.product(range(-1,2),repeat=d))
    for c,p,z in itertools.product(grid,repeat=3):
        m2=add(c,p)
        c2,p2,z2=mul(2,c),mul(2,p),mul(2,z)
        ref=lambda o,v:sub(mul(2,o),v)
        rc=ref(c2,z2)
        phi=ref(m2,rc)
        check("reflection involution",ref(c2,rc)==z2)
        check("equal length extension",sq(sub(c2,rc))==sq(sub(c2,z2)) and
              sq(sub(z2,rc))==4*sq(sub(c2,z2)))
        check("composition inverse",ref(c2,ref(m2,phi))==z2)
        check("translation identity",phi==add(z2,sub(p2,c2)))
        check("continuous family center algebraic identity",ref(m2,ref(c2,c2))==p2)

# Exact radius ledger in doubled units: normalized r=2R, d(c,p)=2a,
# d(c,m)=a; z radius bound 2b, y radius bound 2t.
for R in range(1,65):
    for a in range(R):
        for b in range(R):
            check("forward strict radius",2*b+2*a<4*R and 2*b+a<20*R-a)
        for t in range(3*R):
            check("inverse strict radius",2*t+a<20*R-a and 2*t+2*a<8*R)

# Augmented simplicial homology of cross-polytope links, cones, doubles.
# Sparse Gaussian elimination uses only exact finite-field arithmetic.
def join_s0(faces, i, j):
    return faces | {f+(i,) for f in faces} | {f+(j,) for f in faces}
def cone(faces,i):
    return faces | {f+(i,) for f in faces}

def rank_sparse(columns,p):
    basis={}
    for col in columns:
        c={i:v%p for i,v in col.items() if v%p}
        while c:
            pivot=max(c)
            if pivot not in basis:
                a=pow(c[pivot],-1,p)
                basis[pivot]={j:(a*v)%p for j,v in c.items()}
                break
            a=c[pivot]
            for j,v in basis[pivot].items():
                s=(c.get(j,0)-a*v)%p
                if s: c[j]=s
                elif j in c: del c[j]
    return len(basis)

def red_betti(faces,p):
    by=defaultdict(list)
    for f in sorted(faces): by[len(f)-1].append(f)
    top=max(by)
    boundary={}
    for d in range(0,top+1):
        row={f:j for j,f in enumerate(by[d-1])}
        cols=[{row[f[:i]+f[i+1:]]:(1 if i%2==0 else -1)
               for i in range(len(f))} for f in by[d]]
        # Boundary squared zero is literal for every basis simplex.
        for f in by[d]:
            if d==0: continue
            comp=defaultdict(int)
            for i in range(len(f)):
                g=f[:i]+f[i+1:]
                for j in range(len(g)):
                    comp[g[:j]+g[j+1:]] += (-1)**(i+j)
            check("boundary squared zero", all(v==0 for v in comp.values()))
        boundary[d]=rank_sparse(cols,p)
    return {d:len(by[d])-boundary.get(d,0)-boundary.get(d+1,0)
            for d in range(-1,top+1)}

faces={()}
for n in range(1,8):
    faces=join_s0(faces,2*n-2,2*n-1)
    ball=cone(faces,2*n)
    double=join_s0(faces,2*n,2*n+1)
    for p in (2,3):
        for comp,nonzero in ((faces,n-1),(ball,None),(double,n)):
            betti=red_betti(comp,p)
            for j,v in betti.items():
                check("exact reduced Betti",v==int(j==nonzero))
        link=red_betti(faces,p)
        bball=red_betti(ball,p)
        for k in range(n+1):
            # Contractible B and link L give relative H_k(B,L) = H~_{k-1}(L).
            check("relative local homology degree",link.get(k-1,0)==int(k==n))
            check("ball reduced homology",bball.get(k,0)==0)

# Integer degree bookkeeping for the two towers. This does not verify
# Postnikov convergence or the sheaf-continuity theorems.
for b in range(201):
    for k in range(b+2,2*b+11):
        check("compact tower pi0/pi1 guards",k>b and k-1>b)
    m=b+3
    for k in range(m,2*m+11):
        check("unstable tower pi0/pi1 guards",k>b+1 and k-1>b+1)
    check("finite candidate dimension",m>b and m>=3)

print(json.dumps({"checks":dict(sorted(checks.items())),
                  "total":sum(checks.values()),
                  "scope":"finite exact sanity controls only; no universal topological proof by testing"},
                 sort_keys=True, indent=2))
