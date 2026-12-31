#!/usr/bin/env python3
"""Checks for PROOF.md: chi <= ceil((D+w)/2) + 21 min(D/sqrt(w), D^(2/3)).

Python 3 standard library only.  Run:  python3 verify.py

  A. Enumerates all maximum partial k-colorings of small non-k-colorable graphs and
     checks in exact rational arithmetic: Lemma 1 (cliques), Lemma 2 (donors),
     Lemma 3 (weights), the transfer identity (4), its version with conditions,
     and the factorial moment step.
  B. Runs the threshold recursion (5) of the proof for a grid of (D, w) and checks
     every numerical hypothesis; checks the boundary values of the analytic estimates.
  C. Sharpness examples (blow-ups of C5).
  D. Negative controls: weakened hypotheses must fail.

Finite checks do not prove the theorem. For small D the error term exceeds D/2 and the
theorem is trivial there, so part A tests the lemmas, not the final bound.
"""
import itertools, multiprocessing, os, random, sys
from collections import defaultdict
import math
from fractions import Fraction as Fr

if not __debug__:
    sys.exit("run without -O: assertions carry the checks")

# ---------------------------------------------------------------- graphs
def graph(n, edges):
    N = [set() for _ in range(n)]
    for a, b in edges:
        if a != b:
            N[a].add(b); N[b].add(a)
    return N

def complete(n): return graph(n, itertools.combinations(range(n), 2))

def c5_blowup(sizes):
    part = [i for i, s in enumerate(sizes) for _ in range(s)]
    n = len(part)
    return graph(n, [(a, b) for a, b in itertools.combinations(range(n), 2)
                     if (part[a] - part[b]) % 5 in (0, 1, 4)])

def wheel(r): return graph(r + 1, [(i, (i + 1) % r) for i in range(r)] + [(i, r) for i in range(r)])

def grotzsch():
    e = [(i, (i + 1) % 5) for i in range(5)]
    e += [(5 + i, (i + 1) % 5) for i in range(5)] + [(5 + i, (i - 1) % 5) for i in range(5)]
    return graph(11, e + [(5 + i, 10) for i in range(5)])

def disjoint_union(G, H):
    n = len(G)
    return [set(a) for a in G] + [{n + b for b in a} for a in H]

def clique_containing(N, v=None):
    best = 0
    def rec(size, cand):
        nonlocal best
        best = max(best, size)
        cand = list(cand)
        while cand:
            if size + len(cand) <= best: return
            u = cand.pop()
            rec(size + 1, [x for x in cand if x in N[u]])
    if v is None: rec(0, range(len(N)))
    else: rec(1, N[v])
    return best

def is_clique(N, S): return all(b in N[a] for a, b in itertools.combinations(S, 2))

# ---------------------------------------------------------------- colorings
def partial_colorings(N, k, exact=None):
    """All proper partial k-colorings of maximum size (or of size `exact`); 0 = blank."""
    n = len(N); best = -1; out = []; phi = [0] * n
    def rec(v, cnt):
        nonlocal best, out
        if cnt + n - v < (exact if exact is not None else best): return
        if v == n:
            if exact is not None:
                if cnt == exact: out.append(tuple(phi))
            elif cnt > best: best, out = cnt, [tuple(phi)]
            else: out.append(tuple(phi))
            return
        used = {phi[u] for u in N[v] if u < v}
        for c in range(1, k + 1):
            if c not in used:
                phi[v] = c; rec(v + 1, cnt + 1); phi[v] = 0
        rec(v + 1, cnt)
    rec(0, 0)
    return (best if exact is None else exact), out

def classes(phi, k):
    C = [set() for _ in range(k + 1)]
    for v, c in enumerate(phi): C[c].add(v)
    return C

def step(N, K, A):
    """{v: unique A-neighbor y of v} for those v whose set N(v) & A is one vertex y in K."""
    r = {}
    for v in range(len(N)):
        m = N[v] & A
        if len(m) == 1:
            y = next(iter(m))
            if y in K: r[v] = y
    return r

class Broken(Exception): pass

def need(cond, msg):
    if not cond: raise Broken(msg)

STAT = defaultdict(int)
M0 = 8; EPS0 = Fr(3, 4)
def g(c): return Fr(0) if c < 2 else Fr(3, 4) if c == 2 else Fr(7, 8) if c <= 4 else Fr(1)

def doubled(cell, F):
    """n_i(F): free vertices of K_i lying in a cell with at least two free vertices."""
    size = defaultdict(int)
    for v in F:
        if v in cell: size[cell[v]] += 1
    return sum(s for s in size.values() if s >= 2)

def weight(cells, F):                                      # product over i = 2..j
    r = Fr(1)
    for cell in cells[1:]: r *= g(doubled(cell, F))
    return r

def pointwise(N, k, w, D, C, F, cells, used, label_free=True):
    """Lemmas 1, 2, 3 at one coloring, one chain prescription, free set F."""
    K = cells[-1]; Fj = [h for h in F if h in K]; Nj = len(Fj)
    need(is_clique(N, Fj), "Lemma 1: blank chain ends not a clique")
    Gs = weight(cells, F)
    T = sum((weight(cells, F - {h}) for h in Fj), Fr(0))
    need(T <= Nj * Gs, "T <= N G*")
    total = Fr(0); corr = {8: Fr(0), 20: Fr(0)}; reps = []; singles = 0
    for c in range(1, k + 1):
        if c in used: continue
        K2 = step(N, K, C[c]); Fc = [d for d in F if d in K2]
        size = defaultdict(int)
        for d in Fc: size[K2[d]] += 1
        need(is_clique(N, Fc), "Lemma 1 at depth j+1")
        big = [h for h, s in size.items() if s >= 2]
        singles += sum(1 for s in size.values() if s == 1)
        if big: reps.append(big)
        W0 = {d: weight(cells, F - {d}) for d in Fc}
        total += sum(W0.values(), Fr(0))
        Tp = sum((W0[d] * g(doubled(K2, F - {d})) for d in Fc), Fr(0))
        Gp = Gs * g(doubled(K2, F))
        for m1 in corr: corr[m1] += Tp - m1 * Gp
    for a, b in itertools.combinations(reps, 2):
        need(all(y in N[x] for x in a for y in b), "Lemma 2(a): exposed donors nonadjacent")
        STAT["exposed donor pairs"] += 1
    need(all(b in N[x] for a in reps for x in a for b in Fj), "Lemma 2(a): donor vs blank")
    need(len(reps) + Nj <= w, "Lemma 2(b): |Gamma| + N <= w")
    need(singles <= 2 * D + w, "Lemma 2(c): singles")
    for m1, corrected in corr.items():
        need(total <= ((w - Nj) * (m1 + EPS0) + 2 * D + w) * Gs + corrected, "Lemma 3")
    STAT["pointwise checks"] += 1
    if len(cells) > 1 and Gs > 0: STAT["pointwise, depth >= 2, G* > 0"] += 1
    return total

def family_checks(N, k, phis, depth, Ws, Is, w, D):
    """Transfer identity (4): sum_h G(h) #donors(h) = sum_d G(d) over the family, exactly;
    with conditions H_b < t, the difference is at most k * sum G(h) beta(h)."""
    n = len(N)
    ball2 = [{v} | N[v] | set().union(*[N[u] for u in N[v]]) if N[v] else {v} for v in range(n)]
    for W in Ws:
        for I, t in Is:
            fam0 = []
            for p in phis:
                if any(p[v] for v in W): continue
                F = {v for v in range(n) if p[v] == 0} - W
                if all(len(N[b] & F) < t for b in I): fam0.append((p, classes(p, k), F))
            if not fam0: continue
            for j in range(0, depth + 1):
                fams = defaultdict(list)
                for item in fam0:
                    for cs in itertools.permutations(range(1, k + 1), j):
                        if all(item[1][c] for c in cs):
                            fams[(cs, tuple(frozenset(item[1][c]) for c in cs))].append(item)
                for (cs, As), fam in fams.items():
                    for x in (As[0] if j else range(n)):
                        cells = [step(N, {x}, As[0])] if j else [{h: x for h in N[x]}]
                        for A in As[1:]: cells.append(step(N, cells[-1], A))
                        K = cells[-1]
                        if not K: continue
                        fwd = rev = err = Fr(0); used = set(cs); hit = defaultdict(int); s1 = s2 = 0
                        for p, C, F in fam:
                            Fj = [h for h in F if h in K]; s1 += len(Fj); s2 += len(Fj) * (len(Fj) - 1)
                            for h in Fj:
                                hit[h] += 1
                                G = weight(cells, F - {h})
                                don = sum(1 for c in range(1, k + 1) if c not in used and len(N[h] & C[c]) == 1)
                                nbl = len(N[h] & C[0])
                                need(all(N[h] & C[c] for c in range(1, k + 1)), "blank misses a color")
                                need(nbl >= len(Fj) - 1 or j == 0, "blank neighbors")
                                need(don >= 2 * k - len(N[h]) + nbl - j, "donor count")
                                fwd += G * don
                                if any(b in ball2[h] and len(N[b] & F) >= t - 1 for b in I): err += k * G
                            for c in range(1, k + 1):
                                if c in used: continue
                                K2 = step(N, K, C[c])
                                rev += sum((weight(cells, F - {d}) for d in F if d in K2), Fr(0))
                        if I:
                            need(fwd <= rev + err, "transfer inequality with conditions"); STAT["conditioned families"] += 1
                        else:
                            need(fwd == rev, "transfer identity"); STAT["unconditioned families"] += 1
                            if s2:                          # factorial moment step
                                worst = max(Fr(sum(len([v for v in F if v in K]) - 1 for p, C, F in fam if h in F), hit[h]) for h in hit)
                                need(s2 <= s1 * worst, "factorial moments"); STAT["moment checks"] += 1

def lemma_checks(N, k, phis, depth, w, D):
    for phi in phis:
        C = classes(phi, k); F = C[0]
        def rec(cells, used):
            pointwise(N, k, w, D, C, F, cells, used)
            if len(used) < depth:
                for c in range(1, k + 1):
                    if c not in used and C[c]:
                        K2 = step(N, cells[-1], C[c])
                        if any(d in K2 for d in F): rec(cells + [K2], used | {c})
        for x in range(len(N)):
            if phi[x]:
                K = step(N, {x}, C[phi[x]])
                if K: rec([K], frozenset([phi[x]]))

def part_A():
    rnd = random.Random(20261231); jobs = []
    pairs5 = list(itertools.combinations(range(5), 2))
    for mask in range(1 << 10):                             # every labelled graph on 5 vertices
        jobs.append((graph(5, [e for i, e in enumerate(pairs5) if mask >> i & 1]), 2, 2))
    for n, k in ((4, 2), (5, 3), (6, 3), (6, 4), (7, 3)): jobs.append((complete(n), k, 3))
    jobs += [(wheel(5), 2, 2), (wheel(5), 3, 3), (wheel(7), 3, 3), (grotzsch(), 3, 2),
             (c5_blowup([2] * 5), 3, 2), (c5_blowup([2, 1, 2, 1, 2]), 3, 3), (c5_blowup([3, 1, 3, 1, 1]), 2, 2),
             (disjoint_union(complete(5), complete(4)), 2, 2)]
    for _ in range(120):
        n = rnd.choice((6, 7, 8)); p = rnd.choice((.5, .65, .8))
        jobs.append((graph(n, [e for e in itertools.combinations(range(n), 2) if rnd.random() < p]),
                     rnd.choice((2, 3)), 3))
    with multiprocessing.Pool(min(4, os.cpu_count() or 1)) as pool:
        res = pool.map(one_graph, list(enumerate(jobs)), chunksize=1)
    total = defaultdict(int); used = 0
    for r in res:
        if r is not None:
            used += 1
            for key, v in r.items(): total[key] += v
    print(f"A. {used} non-k-colorable graphs:", dict(total))
    assert used > 500 and len(total) == 6 and min(total.values()) > 5000

def one_graph(arg):
    idx, (N, k, depth) = arg
    rnd = random.Random(idx); STAT.clear()
    size, phis = partial_colorings(N, k); n = len(N)
    if size == n: return None                               # colorable: nothing to test
    depth = min(depth, k); D = max(map(len, N)); w = clique_containing(N)
    lemma_checks(N, k, phis if len(phis) <= 1500 else rnd.sample(phis, 1500), depth, w, D)
    if len(phis) <= 1000 and (n > 5 or idx % 5 == 0):
        v = rnd.randrange(n)
        family_checks(N, k, phis, min(depth, 2), [set(), {v}],
                      [((), 0), (tuple(rnd.sample(range(n), 2)), 1), (tuple(rnd.sample(range(n), 3)), 2)], w, D)
    return dict(STAT)

# ---------------------------------------------------------------- constants
def run_recursion(D, w):
    """Parameters and threshold recursion (5) of the proof. Returns s, J, t, Z."""
    y = max(float(w), D ** (2 / 3)); r = math.sqrt(y); Z = D / r
    s = math.ceil(Z); m1 = 4 * r; assert m1 >= M0
    m = m1; j = 1
    while m < w:
        num = m * (w + 2 * s - j - 1 + m) - 3 * D - w * 0.75
        nxt = num / (w - m)
        assert nxt >= m + m * m / w - 1e-6 * m                                   # growth
        kappa = w + 2 * s - j - 1 + 2 * m + nxt
        assert kappa >= w + 2 * s
        assert w * nxt + 0.75 * w + 3 * D + m * m <= kappa * m * (1 + 1e-9)      # inequality (5)
        m = nxt; j += 1
    J = j; assert J <= r / 2 + 2
    mu = D * (m1 + 1) / (w + 2 * s); assert mu <= 4.5 * Z
    rho = max(1.0, D / (w + 2 * s))
    t = math.ceil(3 + 19.5 * Z)
    assert t * math.log(2) >= math.log(8) + 3 * mu                               # tail bound
    assert t >= math.log2(2 * D * (1 + D * D) * J) + J * math.log2(rho)          # error of conditions
    assert t >= 2 + 3 * math.log2(D)                                             # near conditions
    return s, J, t, Z

def part_B():
    n = 0; worst = 0
    for i in range(0, 193):                                  # D from 2^10 to 2^34
        D = int(2 ** (i / 8 + 10))
        ws = {2, 10, 100, 2000, D // 1000, D // 100, D // 10, D // 4, D // 2, 2 * D // 3, D - 1, D,
              int(D ** (2 / 3)), int(D ** .75)}
        for w in ws:
            if not 2 <= w <= D: continue
            Z = min(D / math.sqrt(w), D ** (2 / 3))
            if 21 * Z >= D / 2: continue                     # bound follows from chi <= D+1
            s, J, t, Z = run_recursion(D, w)
            assert s + t <= 21 * Z; worst = max(worst, (s + t) / Z); n += 1
    # boundary values of the analytic estimates (y > 42^2, D > 42^2)
    D0 = 42 ** 2; L = math.log2(D0)
    assert 1 / (math.e * math.log(2)) < 0.531                # max of sqrt(x) log2(1/x) / 2 on (0,1]
    assert 20.5 * 42 + 5 <= 21 * 42
    # 2+3 log2 D + log2(sqrt(D)/2+2) + (2/3)log2 D + .54 sqrt(D) <= 19.5 sqrt(D) at D0; difference increases
    assert 2 + 3 * L + math.log2(math.sqrt(D0) / 2 + 2) + 2 / 3 * L + .54 * 42 < 19.5 * 42
    # case w < D^(2/3): D^(1/3) > 42; (D^(1/3)/2+2)(1/3)log2 D versus D^(2/3)
    q = 42.0; assert (q / 2 + 2) * math.log2(q) + 2 + 10 * math.log2(q) < 19.5 * q * q
    # comparison with the error 2^17 ceil(log2 D') ceil(sqrt(D')) of Wu and Peng
    for e in range(4, 35):
        assert 21 * 10 ** (2 * e / 3) < 2 ** 17 * math.ceil(math.log2(10 ** e + 1)) * math.sqrt(10 ** e)
    assert 2 ** 17 / 21 > 6241 and 63 / math.sqrt(2) < 44.6 < 45 < 37 * math.sqrt(1.5) and 21 * math.sqrt(3) < 37
    print(f"B. {n} pairs (D,w); max (s+t)/Z = {worst:.3f} <= 21")
    assert n > 1000

# ---------------------------------------------------------------- sharpness
def chromatic(N):
    n = len(N); order = sorted(range(n), key=lambda v: -len(N[v])); phi = [0] * n
    def rec(i, top, k):
        if i == n: return True
        v = order[i]; used = {phi[u] for u in N[v]}
        for c in range(1, min(k, top + 1) + 1):
            if c not in used:
                phi[v] = c
                if rec(i + 1, max(top, c), k): return True
                phi[v] = 0
        return False
    k = 1
    while not rec(0, 0, k): k += 1
    return k

def part_C():
    for m in range(1, 4):
        N = c5_blowup([m] * 5); D = max(map(len, N)); w = clique_containing(N)
        assert (D, w, chromatic(N)) == (3 * m - 1, 2 * m, -(-5 * m // 2))
        assert chromatic(N) == -(-(D + w + 1) // 2)
    eps = Fr(501, 1000); m = 10 ** 6                         # alpha = 2 forces chi >= 5m/2
    assert Fr(5 * m, 2) - ((1 - eps) * 3 * m + eps * 2 * m) == m * (eps - Fr(1, 2)) > 0
    print("C. C5 blow-ups attain ceil((D+w+1)/2); no weight eps > 1/2 is possible")

# ---------------------------------------------------------------- negative controls
def fails(f):
    try: f()
    except Broken as e: return str(e)
    return None

def part_D():
    N = grotzsch(); size, _ = partial_colorings(N, 3)
    bad = partial_colorings(N, 3, exact=size - 1)[1][:3000]
    r1 = fails(lambda: lemma_checks(N, 3, bad, 2, 2, 5)); assert r1            # maximality dropped
    K6 = complete(6); phis = partial_colorings(K6, 3)[1]
    lemma_checks(K6, 3, phis, 2, 6, 5)
    r2 = fails(lambda: lemma_checks(K6, 3, phis, 2, 4, 5)); assert r2          # clique bound w-2
    global g
    good = g; g = lambda c: Fr(0) if c < 2 else Fr(1)                           # wrong weights
    def weights_ok(eps):
        for c in range(2, 40):                              # c doubled vertices, removal leaves >= c-2 (2 if c=3)
            low = 2 if c == 3 else c - 2
            if c * (1 - g(low)) > M0 * (1 - g(c)) + eps: return False
        return True
    assert not weights_ok(EPS0); g = good; assert weights_ok(EPS0) and not weights_ok(Fr(1, 2))
    def no_gain():                                           # threshold too small: recursion decreases
        D = 10 ** 8; w = D; m = 0.5 * math.sqrt(D)
        need((m * (w - 2 + m) - 3 * D - .75 * w) / (w - m) > m, "threshold sqrt(D)/2 with s=0 does not grow")
    r4 = fails(no_gain); assert r4
    print("D. negative controls fail as required:", [r1, r2, "constant weights violate (3)", r4])

if __name__ == "__main__":
    part_A(); part_B(); part_C(); part_D()
    print("ALL CHECKS PASSED")
