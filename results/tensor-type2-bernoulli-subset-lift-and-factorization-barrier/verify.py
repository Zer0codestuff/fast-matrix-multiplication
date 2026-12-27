#!/usr/bin/env python3
if not __debug__:
    raise SystemExit("Verification requires assertions enabled. Remove -O or -OO.")

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, prod, ceil, log, sqrt, e
from random import Random

counts = Counter()


def check(label, condition):
    if not condition:
        raise ArithmeticError(label)
    counts[label] += 1


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def transpose(a):
    return list(zip(*a))


def multiply(a, b):
    return [[dot(row, col) for col in transpose(b)] for row in a]


def gram(a):
    return multiply(a, transpose(a))


def psd(a):
    # Exact successive Schur complements, including singular zero pivots.
    a = [list(map(F, row)) for row in a]
    if a != list(map(list, transpose(a))):
        return False
    while a:
        t = a[0][0]
        if t < 0 or (t == 0 and any(a[0])):
            return False
        a = [[a[i][j] - (a[i][0] * a[0][j] / t if t else 0)
              for j in range(1, len(a))] for i in range(1, len(a))]
    return True


def bounded(a, value):
    b = gram(a)
    return psd([[(value if i == j else 0) - z for j, z in enumerate(row)]
                for i, row in enumerate(b)])


def transition_checks(r):
    # Each mode has two coordinates. Unit factors come from Pythagorean triples.
    factors = [(F(12, 13), F(5, 13)), (F(24, 25), F(-7, 25))]
    x = [2 * a * b for a, b in factors]
    check("unit and lp", all(a*a + b*b == 1 for a, b in factors)
          and sum(z*z for z in x) <= 1)
    states = list(product(range(4), repeat=r))
    amp = {s: prod(factors[k][(m >> k) & 1] for m in s for k in range(2))
           for s in states}
    check("unit and lp", dot(amp.values(), amp.values()) == 1)
    for cut in range(1, r):
        for edge in product(range(2), repeat=r):
            # Build each transition by scanning the row and testing its bits.
            total = 0
            pairs = set()
            for row in states:
                if all(((row[j] >> k) & 1) == (j < cut)
                       for j, k in enumerate(edge)):
                    col = tuple(m ^ (1 << k) for m, k in zip(row, edge))
                    total += amp[row] * amp[col]
                    pairs.add((row, col))
            # Independently generate all contexts from the unselected bits.
            contexts = set()
            for other in product(range(2), repeat=r):
                c = tuple(bit << (1-k) for bit, k in zip(other, edge))
                row = tuple(m + ((j < cut) << k) for j, (m, k) in enumerate(zip(c, edge)))
                col = tuple(m + ((j >= cut) << k) for j, (m, k) in enumerate(zip(c, edge)))
                contexts.add((row, col))
            check("context enumeration", pairs == contexts and len(pairs) == 2**r)
            check("Bernoulli identity", total * 2**r == prod(x[k] for k in edge))


def lift_checks():
    # r=3, p=4, side A has two modes. A uniform probability law on
    # (0,0,0),(1,1,1) gives weights D=(1,1), E=(1/sqrt(2),1/sqrt(2)).
    # Work in units where E is multiplied by sqrt(2), and T by 2**(1/4).
    states = list(product(range(4), repeat=3))
    for signs in product([-1, 1], repeat=2):
        for cap in (1, 2):
            for row_limit, col_limit in product((1, 2), repeat=2):
                allowed = [s for s in states if all(m.bit_count() <= cap for m in s)]
                out = [[0] * len(allowed) for _ in allowed]
                for i, (a, b, c) in enumerate(allowed):
                    for j, (u, v, w) in enumerate(allowed):
                        if (a & b).bit_count() > row_limit or w.bit_count() > col_limit:
                            continue
                        for k in range(2):
                            bit = 1 << k
                            if ((u | v | c) & bit) == 0 and (u+bit, v+bit, c+bit) == (a,b,w):
                                out[i][j] += signs[k]
                active = [row for row in out if any(row)]
                check("trimmed operator PSD", bool(active) and bounded(active, row_limit*col_limit))
    # A non-diagonal dense signed factor and nonuniform product marginals.
    # D=diag(9/25,12/25,12/25,16/25) has Frobenius norm 1 as a 2 by 2 array.
    # E=(3/5,4/5) has norm 1. Use a rational H with orthonormal columns.
    h = [[F(1,2), F(s,2)] for s in (1,-1,-1,1)]
    check("dense contraction", bounded(h, 1) and not bounded(h, F(99,100)))
    # Check the marginal weights separately via their squared norms.
    d = [F(3,5)**2, F(3,5)*F(4,5), F(4,5)*F(3,5), F(4,5)**2]
    w = [F(3,5), F(4,5)]
    check("admissibility", dot(d,d) == dot(w,w) == 1)
    for side in (1, 2):
        weights = w if side == 1 else d
        edges = list(product(range(2), repeat=side))
        # Conditional moments from all unselected-bit assignments.
        for edge in edges:
            for probs in ((F(1,5), F(1,3)), (F(1,2), F(1,2))):
                law = []
                for other in product(range(2), repeat=side):
                    mass = prod(probs[1-k] if b else 1-probs[1-k]
                                for k,b in zip(edge,other))
                    value = sum(weight for u, weight in zip(edges, weights)
                                if all(k == l or b for k,l,b in zip(edge,u,other)))
                    law.append((mass,value))
                check("conditional probability", sum(m for m,v in law) == 1)
                for q in range(1, 10):
                    moment = sum(m*v**q for m,v in law)
                    check("conditional moments", moment**2 <= factorial(q+1)**side)
                    tail = sum(m for m,v in law if v*v > 4*(q+1)**side)
                    check("weight cutoff", tail*2**q <= 1)
    # Force nonempty tails on a larger diagonal example.
    for n in (16, 25, 36, 49, 64):
        for q in (1, 2, 3):
            # Uniform p=4 input and t=1/sqrt(n) upper probability in two modes.
            # Their intersection count has distribution 1+Bin(n-1,1/n).
            mass = [F(comb(n-1,k)*(n-1)**(n-1-k), n**(n-1)) for k in range(n)]
            tail = sum(m for k,m in enumerate(mass) if k+1 > 2*(q+1))
            check("positive rejection", 0 < tail <= F(1,2**q))
            check("conditional moments", sum(m*(1+k)**q for k,m in enumerate(mass))
                  <= factorial(q+1))


def matrix_checks():
    # Rank-one signed matrices with explicit diagonal witnesses at p=4.
    for u,v in product(((1,0),(0,1),(1,1),(1,-1)), repeat=2):
        t = [[a*b for b in v] for a in u]
        for x,y,z in ((u,v,t),(v,u,transpose(t))):
            # TT^t <= ||u||_1 ||v||_2^2 diag(|u|), by weighted Cauchy.
            c = sum(map(abs,x))*dot(y,y)
            check("diagonal domination", psd(
                [[(c*abs(x[i]) if i == j else 0)-w for j,w in enumerate(row)]
                 for i,row in enumerate(gram(z))]))
    # Weights for coordinate matrices. Use d=4, p=4, S^2=1.
    rng = Random(112193)
    for _ in range(50):
        cells = [(rng.randrange(4),rng.randrange(4)) for i in range(12)]
        left,right = [Counter(a) for a in transpose(cells)]
        w,z = [[F(1,2)+F(c[j],12) for j in range(4)] for c in (left,right)]
        check("common weights", dot(w,w) <= 4 and dot(z,z) <= 4)
        for side in (0,1):
            for j in range(4):
                check("whitened variance", sum(1/(12*w[a]*z[b]) for a,b in cells
                      if (a,b)[side] == j) <= 2)
    # Exact Wick expansion of symmetric matrix powers by polynomial multiplication.
    a,b = [[1,2],[2,-1]], [[2,-1],[-1,1]]
    v = [[x+y for x,y in zip(r,s)] for r,s in zip(gram(a),gram(b))]
    bound = max(sum(map(abs,row)) for row in v)
    powers = {0:[[1,0],[0,1]]}
    def moment(n):
        return 0 if n%2 else prod(range(1,n,2))
    for n in range(1,17):
        nxt = defaultdict(lambda: [[0,0],[0,0]])
        for i,val in powers.items():
            for j,mat in enumerate((a,b)):
                mat2 = multiply(val,mat)
                for u,vv in product(range(2),repeat=2):
                    nxt[i+j][u][vv] += mat2[u][vv]
        powers = nxt
        trace = sum((mat[0][0]+mat[1][1])*moment(i)*moment(n-i)
                    for i,mat in powers.items())
        check("Gaussian trace", trace == 0 if n%2 else 0 <= trace <= 2*moment(n)*bound**(n//2))


def examples():
    # Polarization, repeated indices and disjoint block embedding.
    for r in range(2,7):
        for k in range(r+1):
            # P(x,y)=x^k y^(r-k).
            vectors = [(j-2, 3-j) for j in range(r)]
            polar = 0
            for sign in product((-1,1),repeat=r):
                a,b = [dot(sign,col) for col in transpose(vectors)]
                polar += prod(sign)*a**k*b**(r-k)
            ref = sum(prod(vectors[j][int(i>=k)] for i,j in enumerate(perm))
                      for perm in permutations(range(r)))
            check("polarization", polar == 2**r*ref)
        a = defaultdict(int)
        for edge in product(range(2), repeat=r):
            for indices in permutations(tuple(2*j+k for j,k in enumerate(edge))):
                a[indices] += (-1)**sum(edge)
        check("disjoint symmetrization", len(a) == 2**r*factorial(r)
              and sum(map(abs,a.values())) == len(a))
        for t in range(101):
            check("block optimum", t**(r-1)*(100-t)*r**r <= (r-1)**(r-1)*100**r)
    for n in range(1,8):
        signs = list(product((-1,1),repeat=n))
        for z in signs:
            check("diagonal cube", max(abs(dot(z,s)) for s in signs) == n)
    # Complex multiplication cubic. Compare grouped tensor square on the
    # unnormalized diagonal with a direct coefficient contraction.
    coeff = {e: (1,0,-1,0)[sum(e)] for e in product(range(2), repeat=3)}
    square = sum(c*z*prod(int(i==j) for i,j in zip(u,v))
                 for u,c in coeff.items() for v,z in coeff.items())
    check("grouped square", square == 4 and F(square**2, 2**3) == 2)
    for x,y in product(range(-6,7), repeat=2):
        check("complex cubic", (x**3-3*x*y*y)**2+(3*x*x*y-y**3)**2 == (x*x+y*y)**3)
    # Walsh, cyclic and fixed-seed signed permutation matrices.
    rng = Random(337)
    for d in (2,4,8):
        walsh = [[(-1)**((i&j).bit_count()) for j in range(d)] for i in range(d)]
        for kind in range(3):
            for i in range(d):
                perm = list(range(d))
                if kind == 2:
                    rng.shuffle(perm)
                mat = [[walsh[(a+i)%d][b] if kind == 0 else
                        int((perm[a]+i)%d == b)*(-1)**(a+i) for b in range(d)]
                       for a in range(d)]
                c = d if kind == 0 else 1
                check("slice Gram", gram(mat) == [[c*int(a==b) for b in range(d)] for a in range(d)])
                for y in product((-1,1),repeat=d):
                    vals = [dot(row,y) for row in mat]
                    check("slice evaluations", dot(vals,vals) == c*d)


def steiner():
    lines = [t for t in combinations(range(1,8),3) if t[0]^t[1] == t[2]]
    check("Fano incidence", len(lines) == 7 and
          len({pair for t in lines for pair in combinations(t,2)}) == 21)
    words = sorted({tuple(prod(x[j-1] for j in t) for t in lines)
                    for x in product((-1,1), repeat=7)})
    forms = [w for w in words if w[0] == -1]
    check("Fano orbit", len(words) == 16 and len(forms) == 8 and
          gram(transpose(forms)) == [[8*int(i==j) for j in range(7)] for i in range(7)])
    hist = Counter()
    for signs in product((-1,1),repeat=8):
        coeff = [dot(signs,c) for c in transpose(forms)]
        value = max(dot(coeff,w) for w in words)
        hist[value] += 1
        incident = max(sum(b*b for b,t in zip(coeff,lines) if i in t) for i in range(1,8))
        check("Fano Cauchy", 9*value**2 <= 21*7*incident)
    check("Fano histogram", hist == {0:2,8:70,10:112,12:56,14:16}
          and sum(v*n for v,n in hist.items()) == 2576)


def compression():
    # Exact positive rescaling and elimination of redundant full covariance atoms.
    for m in range(2,8):
        atoms = [tuple([1]+[x[i]*x[j] for i in range(m) for j in range(i,m)])
                 for x in product((-1,1),repeat=m)]
        w = [F(j+1) for j in range(len(atoms))]
        def aggregate():
            return [dot(w,col) for col in transpose(atoms)]
        before = aggregate()
        while sum(x>0 for x in w) > len(before):
            basis = {}
            for j,t in enumerate(w):
                if not t:
                    continue
                a = list(map(F,atoms[j]))
                rel = [F(i==j) for i in range(len(w))]
                for k,(b,c) in basis.items():
                    z = a[k]
                    if z:
                        a = [x-z*y for x,y in zip(a,b)]
                        rel = [x-z*y for x,y in zip(rel,c)]
                if not any(a):
                    step = min(x/z for x,z in zip(w,rel) if z>0)
                    w = [x-step*z for x,z in zip(w,rel)]
                    check("covariance elimination", min(w)>=0 and aggregate()==before)
                    break
                k = next(i for i,x in enumerate(a) if x)
                basis[k] = ([x/a[k] for x in a], [z/a[k] for z in rel])
            else:
                raise ArithmeticError("missing dependence")


def constants():
    for d,r,n in product((2,3,7,32,127,1024), range(2,9), (1,3,100,10**9)):
        q = ((r+2)*n*d**r-1).bit_length()
        check("error budget", (r+2)*n*d**r <= 2**q < 2*(r+2)*n*d**r)
        for p in (2,3,4,6,9,24):
            L = d**(1-2/p)
            M = ceil(2*L)+q+1
            h = ceil(log(2)+r*M*log(d+1))
            check("size and variance", L+(q-M+1)*log(2) <= 0 and h>=log(2)+r*M*log(d+1)
                  and 2**(r+1)*(q+1)**(r/p)*sqrt(2*e*h)>0)
            check("gap exponent", F(r)-F(r,p)-F(r//2,2)-(F(r+1,2)-F(r,p))
                  == F((r+1)//2-1,2))
        check("union bound", 2*F(1,4**d)<1)


if __name__ == "__main__":
    for order in range(2,6):
        transition_checks(order)
    lift_checks()
    matrix_checks()
    examples()
    steiner()
    compression()
    constants()
    for name in sorted(counts):
        print(f"{name}: {counts[name]}")
    print("PASS",sum(counts.values()),"checks in",len(counts),"categories")
