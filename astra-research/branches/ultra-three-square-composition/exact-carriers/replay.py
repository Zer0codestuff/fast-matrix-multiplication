#!/usr/bin/env python3
"""Exact standalone replay of the carrier formulas and characteristic certificates."""
from collections import Counter
from itertools import combinations, product
from math import comb
import json
import random


def bank_size(s):
    if s == 0:
        return 0
    return next(r for r in range(2, 2*s+1) if comb(r, 2) >= s)


def carriers(widths):
    m = len(widths)
    r = max(bank_size(sum(w >= 3 for w in widths)), int(max(widths) >= 2))
    edge_iter = iter(combinations(range(r), 2))
    idx = [next(edge_iter) if w >= 3 else (0,) if w == 2 else ()
           for w in widths]
    C = [{h: 1} for h in range(m)]
    C += [{h: 1 for h, S in enumerate(idx) if a in S} for a in range(r)]
    plans = []
    use_extra = max(widths) == 4
    if use_extra:
        accum = Counter()
        for i, f in enumerate(C):
            for h, w in f.items():
                accum[h] += w*(1 if i >= m else -1)
        C.append({h: w for h, w in accum.items() if w})
    for h, (w, S) in enumerate(zip(widths, idx)):
        plan = [{h: 1}]
        for a in S:
            plan.append({m+a: 1} | {g: -1 for g in C[m+a] if g != h})
        if w == 4:
            used = set().union(*(set(d) for d in plan))
            plan.append({m+r: 1} | {i: (1 if i < m else -1)
                                   for i in range(m+r) if i not in used})
        assert w == len(plan)
        plans.append(plan)
    return C, plans, m, r


def one_wide(widths):
    m=len(widths)
    t=sum(w>=3 for w in widths)
    assert sum(w==4 for w in widths)==1
    r=bank_size(t+2)
    T=(0,1,2)
    pairs=iter(a for a in combinations(range(r),2) if not set(a)<=set(T))
    S=[T if w==4 else next(pairs) if w==3 else (0,) if w==2 else () for w in widths]
    C=[{a:1} for a in range(m)] + [{a:1 for a,J in enumerate(S) if h in J}
                                     for h in range(r)]
    plans=[[{h:1}]+[{m+j:1}|{a:-1 for a in C[m+j] if a!=h} for j in J]
           for h,J in enumerate(S)]
    assert [len(row) for row in plans]==list(widths)
    return C,plans,r


def wide_block(widths):
    m=len(widths)
    b=sum(w==4 for w in widths); t=sum(w>=3 for w in widths)
    s=bank_size(b);r=bank_size(t+s)
    assert r>=s+1
    J=[i for i,w in enumerate(widths) if w==4]+[i for i,w in enumerate(widths) if w==3]
    local=J[:comb(s,2)];ext=J[comb(s,2):]
    inside=dict(zip(local,combinations(range(s),2)))
    outside=dict(zip(ext,((a,b) for a,b in combinations(range(r),2) if b>s)))
    assert len(outside)==len(ext)
    sets=[inside[h]+(s,) if h in inside else outside[h] if h in outside else
          (0,) if w==2 else () for h,w in enumerate(widths)]
    C=[{a:1} for a in range(m)] + [{a:1 for a,J in enumerate(sets) if j in J}
                                     for j in range(r)]
    plans=[]
    for h,W in enumerate(widths):
        inds=inside[h] if h in inside else sets[h]
        plan=[{h:1}] + [{m+j:1}|{a:-1 for a in C[m+j] if a!=h} for j in inds]
        if W==4:
            used=set().union(*(set(d) for d in plan))
            q={m+s:1}
            for a in local:
                if a not in used: q[a]=1
            for j in range(s):
                if m+j not in used: q[m+j]=-1
            poll=Counter()
            for i,c in q.items():
                for g,v in C[i].items():
                    if g not in inside: poll[g]+=c*v
            for g,w in poll.items():
                if w:
                    assert g not in used and abs(w)==1
                    q[g]=-w
            plan.append(q)
        plans.append(plan)
    assert [len(row) for row in plans]==list(widths)
    return C,plans,r


def simplex(m, copies):
    S = list(range(1, 1 << m))
    pos = {k: i for i, k in enumerate(S)}
    C = [{i: 1 for i in range(m) if k >> i & 1} for k in S]
    P = []
    for h in range(m):
        d = 1 << h
        row = [{pos[d]: 1}]
        row += [{pos[k | d]: 1, pos[k]: -1} for k in S if not (k & d)]
        assert len(row) == 1 << (m-1)
        P.append([{copies_i*len(C)+i: t for i, t in a.items()}
                  for copies_i in range(copies) for a in row])
    return C*copies, P


def exact_identity(C, P):
    m = len(P)
    count = updates = 0
    for h, row in enumerate(P):
        actual = Counter()
        used = set()
        for j, S in enumerate(row):
            assert not (used & set(S))
            used |= set(S)
            for i, c in S.items():
                assert abs(c) == 1
                for a, b in C[i].items():
                    actual[a, j, j] += c*b
                    updates += 1
        for a, j, k in product(range(m), range(len(row)), range(len(row))):
            assert actual[a, j, k] == (a == h and j == k)
            count += 1
    return [count, updates]


def mdot(a, b):
    return [sum(a[2*i+k] * b[2*k+j] for k in range(2))
            for i in range(2) for j in range(2)]


def add(a, b, c=1):
    for i, b_i in enumerate(b):
        a[i] += c*b_i
    return a


def ring_replay(C, P, rng, mod):
    m = len(P)
    A = [[rng.randrange(-9, 10) for _ in range(4)] for _ in range(m)]
    Y = [[[rng.randrange(-9, 10) for _ in range(4)] for _ in row] for row in P]
    EA = [[0]*4 for _ in C]
    for i, v in enumerate(C):
        for h, c in v.items():
            add(EA[i], A[h], c)
    out = [[[0]*4 for _ in row] for row in P]
    for h, row in enumerate(P):
        enc = {}
        for j, U in enumerate(row):
            for i in U:
                assert i not in enc
                enc[i] = Y[h][j]
        # Independent sector output from each full carrier call.
        B = {i: mdot(EA[i], enc[i]) for i in enc}
        for j, U in enumerate(row):
            for i, c in U.items():
                add(out[h][j], B[i], c)
            want = mdot(A[h], Y[h][j])
            assert all(((a-b) % mod if mod else a-b) == 0
                       for a, b in zip(out[h][j], want))
    return sum(len(row) for row in P)


def det_mod(A, p):
    A = [r[:] for r in A]
    ans = 1
    for i in range(len(A)):
        kk = next((k for k in range(i, len(A)) if A[k][i] % p), None)
        if kk is None:
            return 0
        if kk != i:
            A[i], A[kk] = A[kk], A[i]
            ans = -ans
        ans = ans*A[i][i] % p
        iv = pow(A[i][i], -1, p)
        for k in range(i+1, len(A)):
            c = A[k][i]*iv % p
            for j in range(i+1, len(A)):
                A[k][j] = (A[k][j]-c*A[i][j]) % p
    return ans % p


def sigma(A, k, p):
    return sum(det_mod([[A[i][j] for j in S] for i in S], p)
               for S in combinations(range(len(A)), k)) % p


def char_test(p, power, b, loops, rng):
    n = power+b; minors = comb(n, power)
    for _ in range(loops):
        X = [[rng.randrange(p) for _ in range(b)] for _ in range(n)]
        Y = [[rng.randrange(p) for _ in range(n)] for _ in range(b)]
        T = [[sum(X[i][k]*Y[k][j] for k in range(b)) % p
              for j in range(n)] for i in range(n)]
        d = sum(T[i][i] for i in range(n)) % p if b == 1 else rng.randrange(p)
        A = [[(T[i][j] - (i == j)*d) % p for j in range(n)] for i in range(n)]
        assert sigma(A, power, p) == pow(-d, power, p)
    return [p, power, b, loops, loops*minors]


def rank_gf2(rows):
    H = {}
    for p in rows:
        while p:
            k = p.bit_length()-1
            if k not in H:
                H[k] = p
                break
            p ^= H[k]
    return len(H)


def phi_check(r):
    E, _, m, s = carriers([3]*comb(r, 2))
    assert r == s
    coord = lambda tv: sum(1<<j for j in tv)
    E = [coord(row) for row in E]
    H = []
    pairs = list(combinations(range(r), 2))
    for j in range(r):
        H.append((1<<(m+j)) | coord(i for i, S in enumerate(pairs) if j in S))
    def evalT(u):
        s = 0
        while u:
            k = u.bit_length()-1
            s ^= E[k]
            u ^= 1<<k
        return s
    assert all(not evalT(q) for q in H)
    values = [evalT(H[a] & H[b]) for a, b in pairs]
    assert values == [1<<i for i in range(m)]
    # Transport Φ's outputs so the preimage of the first unit has polar rank 10.
    if r >= 10:
        omega = sum(1<<pairs.index((a, a+1)) for a in range(0, 10, 2))
        tail = omega ^ 1
        transport = lambda v: v ^ (tail if v&1 else 0)
        newE = [transport(row) for row in E]
        assert rank_gf2(newE) == rank_gf2(E) == m
        assert transport(evalT(sum(H[a]&H[a+1] for a in range(0, 10, 2)))) == 1
        P = [0]*r
        for i, (a, b) in enumerate(pairs):
            if omega >> i & 1:
                P[a] |= 1<<b
                P[b] |= 1<<a
        assert rank_gf2(P) == 10
    return [r, m, len(values), 10 if r >= 10 else 0]


def run():
    rng = random.Random(48729)
    f = []
    for m in range(1, 65):
        for w in (3, 4):
            E, P, M, r = carriers([w]*m)
            assert len(E) == m+r+int(w == 4)
            assert comb(r, 2)>=m and comb(r-1, 2)<m
            f.append([m, w, len(E), *exact_identity(E, P)])
    hcases = []
    for m in range(1, 5):
        hcases += list(product(range(1, 5), repeat=m))
    for m in (13, 30, 79):
        hcases += [tuple(rng.randrange(1, 5) for _ in range(m)) for _ in range(4)]
    g = []
    rings = 0
    for W in hcases:
        E, P, M, r = carriers(W)
        g.append([len(E), *exact_identity(E, P)])
        if len(W)<=5 and sum(W) % 4 == 2:
            for mod in (0, 2, 3, 4, 8, 11):
                rings += ring_replay(E, P, rng, mod)
    one=[]
    for m in range(1,65):
        for _ in range(3):
            widths=[rng.randrange(1,4) for _ in range(m)]
            widths[rng.randrange(m)]=4
            E,P,a=one_wide(widths)
            assert len(E)==m+a
            assert comb(a,2)>=sum(w>=3 for w in widths)+2
            assert comb(a-1,2)<sum(w>=3 for w in widths)+2
            one.append([m,a,*exact_identity(E,P)])
    wide=[]
    for m in range(1,65):
        for b in sorted({min(m,3),max(1,m//2),m}):
            W=[4]*b+[rng.randrange(1,4) for _ in range(m-b)]
            rng.shuffle(W)
            E,P,sz=wide_block(W)
            wide.append([m,b,sz,*exact_identity(E,P)])
    k = []
    for m in range(1, 7):
        for b in (1, 2):
            E, P = simplex(m, b)
            n = len(P[0])
            assert len(E) == sum((n+(1<<j)-1)//(1<<j) for j in range(m))
            k.append([m, b, len(E), n, *exact_identity(E, P)])
    l = [char_test(p, p, 1, 60, rng) for p in (2, 3, 5, 7)]
    l += [char_test(p, a, b, 40, rng)
          for p, a, b in ((2,4,2),(2,4,3),(2,8,2),(3,3,2))]
    geom = [phi_check(r) for r in range(2, 16)]
    return dict(uniform=f, wide_block_cases=len(wide), wide_block_coefficients=sum(a[3] for a in wide), one_wide_cases=len(one), one_wide_coefficients=sum(a[2] for a in one), heterogeneous_cases=len(g),
                heterogeneous_coefficients=sum(a[1] for a in g),
                heterogeneous_updates=sum(a[2] for a in g),
                ordered_block_outputs=rings, large_widths=k,
                characteristic_checks=l, geometric_cases=geom)


print(json.dumps(run(), sort_keys=True, indent=2))
