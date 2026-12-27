#!/usr/bin/env python3
if not __debug__:
    raise SystemExit("Refusing optimized Python: verification requires __debug__.")

from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations
from math import ceil, isqrt, prod, log, sqrt

counts = Counter()


def check(name, statement):
    if not statement:
        raise ArithmeticError(name)
    counts[name] += 1


def integer(x):
    # All complex arithmetic on the exhaustive examples is Gaussian integer.
    if x.imag or abs(x.real) >= 2**52 or int(x.real) != x.real:
        raise ArithmeticError("nonintegral statistic")
    return int(x.real)


def subsets(sites):
    return [t for k in range(len(sites)+1) for t in combinations(sites, k)]


def adj(A):
    return [[v.conjugate() for v in col] for col in zip(*A)]


def mm(A, B):
    cols = list(zip(*B))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in A]


def add(A, B, sign=1):
    return [[x+sign*y for x, y in zip(r, t)] for r, t in zip(A, B)]


def scale(A, s):
    return [[s*x for x in row] for row in A]


def norm2(A):
    return integer(sum(x*x.conjugate() for row in A for x in row))


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def kron(A, B):
    return [[x*y for x in a for y in b] for a in A for b in B]


def tensor(factors):
    out = [[1]]
    for A in factors:
        out = kron(out, A)
    return out


def column(x):
    return [[v] for v in x]


def probes(n, a):
    # Quotient by harmless overall phase. Use integer weights.
    alphabet = (1, -1) if a == 2 else (1, -1, 1j, -1j)
    h = len(alphabet)**(n-1)
    for i in range(n):
        yield eye(n)[i], n, a*h
    for v in product(alphabet, repeat=n-1):
        yield (1,)+v, 1, n*n


def outer(x, b):
    return scale(mm(column(x), adj(column(x))), b)


def moments():
    for a, n in product((1, 2), range(2, 6)):
        law = [(outer(v, b), w) for v, b, w in probes(n, a)]
        mass = sum(w for _, w in law)
        for i, j in product(range(n), repeat=2):
            check("isotropy", sum(w*X[i][j] for X, w in law) == mass*(i == j))
        for i, j, k, l in product(range(n), repeat=4):
            observed = sum(w*X[i][j]*X[k][l] for X, w in law)
            pairs = ((i == j and k == l)+(i == l and j == k)
                     + (a == 2 and i == k and j == l))
            check("fourth_entries", observed*(n+a) == n*mass*pairs)
        for B in (eye(n), [[i-j for j in range(n)] for i in range(n)],
                  [[i*j-2 for j in range(n)] for i in range(n)]):
            observed = [[0]*n for _ in range(n)]
            for X, w in law:
                Z = add(X, eye(n), -1)
                tr = sum(Z[i][j]*B[j][i] for i, j in product(range(n), repeat=2))
                observed = add(observed, scale(Z, w*tr))
            tr = sum(B[i][i] for i in range(n))
            target = add(scale(B, n), scale(eye(n), tr), -1)
            if a == 2:
                target = add(target, adj(target))
            check("moment_operator", scale(observed, n+a) == scale(target, mass))


def index(bits, mask):
    out = 0
    for i in mask:
        out = 2*out+bits[i]
    return out


def contract(B, sites, keep, Z):
    out = [[0]*(2**len(keep)) for _ in range(2**len(keep))]
    rest = [i for i in sites if i not in keep]
    strings = list(product(range(2), repeat=len(sites)))
    ix = [dict(zip(sites, t)) for t in strings]
    labels = [index(t, keep) for t in ix]
    for i, u in enumerate(ix):
        for j, v in enumerate(ix):
            out[labels[i]][labels[j]] += B[i][j]*prod(Z[h][v[h]][u[h]] for h in rest)
    return out


def interpolate(M, vectors):
    # Gaussian integer Lagrange weights with a common factorial denominator.
    q = len(vectors)
    out = [[0] for _ in M]
    den = prod(range(1, q+1))
    for j in range(q+1):
        others = [h for h in range(q+1) if h != j]
        w = (den//prod(j-h for h in others))*prod(1j-h for h in others)
        arg = tensor(column([int(x.real+j*x.imag) for x in v]) for v in vectors)
        out = add(out, scale(mm(M, arg), w))
    check("interpolation", out == scale(mm(M, tensor(map(column, vectors))), den))


def exhaustive(q, a):
    sites = tuple(range(q))
    sets = subsets(sites)
    I = [eye(2)]*q
    V = [[(i*7+j*j+3*i*j+1) % 9-4 for j in range(5)] for i in range(2**q)]
    M = add(mm(V, adj(V)), eye(2**q))
    marg = {s: contract(M, sites, s, I) for s in sets}
    A = {(): [[0]]}
    for s in sets[1:]:
        v = column([(j+sum(s)) % 3-1+(1j*(j % 2) if a == 1 else 0)
                    for j in range(2**len(s))])
        A[s] = mm(v, adj(v))
    # Clear all smoothing denominators with a common scaling of M and A.
    mult = (2+a)**q
    smooth = {}
    for t in sets[1:]:
        smooth[t] = scale(A[t], 0)
        truth = scale(A[t], 0)
        mass_t = 0
        for v in sets:
            if set(t).issubset(v):
                w = (2+a)**len(t)*a**(len(v)-len(t))*2**(q-len(v))
                mass_t += w
                smooth[t] = add(smooth[t], scale(contract(A[v], v, t, I), w))
                truth = add(truth, scale(contract(marg[v], v, t, I), w))
        check("smoothing_weights", mass_t == mult and truth == scale(marg[t], mult))
    M = scale(M, mult)
    A = {t: scale(A[t], mult) for t in sets}
    marg = {t: scale(marg[t], mult) for t in sets}
    smoothed_error = {t: add(marg[t], smooth[t], -1) for t in sets[1:]}
    D = {s: add(marg[s], A[s], -1) for s in sets}
    law = list(probes(2, a))
    mass = sum(w for _, _, w in law)**q
    sums = {s: scale(A[s], 0) for s in sets}
    c, f = F(2*a, 2+a), F(2, 2+a)
    energy, cross, pieces = Counter(), Counter(), Counter()
    for draw in product(law, repeat=q):
        vs, bs, ws = zip(*draw)
        w = prod(ws)
        X = [outer(v, b) for v, b in zip(vs, bs)]
        Z = [add(x, eye(2), -1) for x in X]
        raw = tensor(map(column, vs))
        mx = mm(M, raw)
        if a == 1:
            interpolate(M, vs)
        full = scale(mm(mx, adj(raw)), prod(bs))
        for s in sets:
            xs = tensor(X[i] for i in s)
            data = contract(full, sites, s, I)
            predicted = scale(A[s], 0)
            controls = scale(A[s], 0)
            for t in sets:
                if not set(s).issubset(t):
                    continue
                controls = add(controls, contract(A[t] if t == s else smooth[t], t, s, Z))
                piece = contract(D[t] if t == s else smoothed_error[t], t, s, Z)
                predicted = add(predicted, piece)
                pieces[s, t] += w*norm2(piece)
            B = add(data, mm(controls, xs), -1)
            check("action_expansions", B == mm(predicted, xs))
            sums[s] = add(sums[s], scale(B, w))
            cross[s] += w*norm2(predicted)
            diff = add(B, D[s], -1)
            dim = len(B)
            for rank in (1, dim) if dim > 1 else (1,):
                energy[s, rank] += w*norm2([row[:rank] for row in diff])
            if s:
                v = column([(-1)**j for j in range(dim)])
                energy[s, -1] += w*norm2(mm(diff, v))
            else:
                check("real_control", B[0][0].imag == 0)
    for s in sets:
        check("unbiased", sums[s] == scale(D[s], mass))
        bound = 0
        total = 0
        for t in sets:
            if set(s).issubset(t):
                total += pieces[s, t]
                term = c**(len(t)-len(s))*norm2(D[t] if t == s else smoothed_error[t])
                check("contraction_bounds", pieces[s, t] <= mass*term)
                bound += (norm2(D[s]) if s == t else
                          c**(len(t)-len(s))*f**(q-len(t))*norm2(D[t]))
        check("orthogonality", total == cross[s])
        check("smoothing_inequality", total <= mass*bound)
        if s:
            dim = len(A[s])
            for rank in (1, dim, -1):
                mul = dim if rank == -1 else rank
                check("projector_variances", energy[s, rank] <=
                      mass*mul*(f+c)**len(s)*bound)
        else:
            check("scalar_variance", energy[s, 1] == total-mass*norm2(D[s]))
            check("scalar_bound", energy[s, 1] <=
                  mass*((f+c)**q-f**q)*max(norm2(D[t]) for t in sets[1:]))


def compression():
    # A finite full-response example with a non-coordinate eigenbasis.
    # An orthogonal product sign basis realizes any prescribed diagonal
    # empirical operator in that basis by repeating individual queries.
    H = tensor([[[1, 1], [1, -1]]]*4)
    n = len(H)
    def diagonal(v):
        return mm(scale([[x*y for x, y in zip(row, v)] for row in H], F(1, n)), adj(H))
    def sq(A):
        return sum(x*x for row in A for x in row)
    def projector(ids):
        return diagonal([int(i in ids) for i in range(n)])
    def batch(D, weights):
        out = scale(eye(n), 0)
        for row, w in zip(adj(H), weights):
            x = column(row)
            out = add(out, scale(mm(mm(D, x), adj(x)), w))
        return scale(out, F(1, sum(weights)))
    for seed in range(1, 25):
        spectrum = [(seed*i+3*i*i) % 19+1 for i in range(n)]
        old = [0]*n
        old[seed % n] = seed+3
        lam = [x-y for x, y in zip(spectrum, old)]
        D = diagonal(lam)
        P = eye(n)
        active = list(range(n))
        for r in (16, 8, 4):
            weights = [(i*i+seed*r+i*seed) % 7+1 for i in range(n)]
            B = batch(D, weights)
            G = mm(B, P)
            sig = [F(n*abs(lam[i])*weights[i], sum(weights)) if i in active
                   else 0 for i in range(n)]
            order = sorted(range(n), key=sig.__getitem__, reverse=True)
            nxt = order[:r//2]
            Q = projector(nxt)
            J = add(eye(n), Q, -1)
            check("spectral_truncations", sq(mm(J, G)) ==
                  sum(sig[i]**2 for i in order[r//2:]))
            p = 1
            V = projector(sorted(active, key=lambda i: -abs(lam[i]))[:p])
            tail = sq(mm(mm(D, P), add(eye(n), V, -1)))
            noise = add(B, D, -1)
            check("compression_singular", sig[order[r//2]]**2 <=
                  F(8, r)*(tail+sq(mm(noise, P))))
            check("compression_split", sq(mm(J, D)) <=
                  sq(mm(add(eye(n), P, -1), D))+tail+
                  2*sq(mm(noise, V))+2*p*sig[order[r//2]]**2)
            P, active = Q, nxt
        B = batch(D, [1+(seed+i) % 4 for i in range(n)])
        T = add(diagonal(old), mm(B, P))
        vals = [old[i]+(F(n*lam[i]*(1+(seed+i) % 4), 40) if i in active else 0)
                for i in range(n)]
        check("terminal_estimates", T == diagonal(vals))
        keep = sorted(range(n), key=lambda i: -abs(vals[i]))[:2]
        est = mm(T, projector(keep))
        M = diagonal(spectrum)
        check("terminal_errors", sq(add(est, M, -1)) <=
              10*sq(add(T, M, -1))+sum(spectrum)**2)


def lower_checks():
    # Build covariance directly from independent upper triangle coordinates.
    for d in range(2, 10):
        H = [[int(i == j)-F(2, d) for j in range(d)] for i in range(d)]
        check("orthogonal_frames", mm(H, adj(H)) == eye(d))
        innovations = []
        for i in range(d):
            for j in range(i, d):
                entries = []
                for a in range(d):
                    for b in range(a, d):
                        coeff = H[i][a]*H[j][b]
                        if a != b:
                            coeff += H[i][b]*H[j][a]
                        entries.append((coeff, 1+(a == b)))
                for prev in innovations:
                    check("independent_innovations",
                          sum(x*y*w for (x, w), (y, _) in zip(prev, entries)) == 0)
                innovations.append(entries)
                check("innovation_variance", sum(x*x*w for x, w in entries) ==
                      1+(i == j))
                check("innovation_shift", sum(x for x, w in entries if w == 2)
                      == (i == j))
    for D in (32, 33, 64, 127, 512, 2048, 16384, 100000):
        for s in (1, 2, D, D*D, 16*D*D):
            v = F(2, 256*D)
            delta2 = F(4, D*D*s)
            kl = s*delta2/(2*v)
            check("gaussian_kl", kl == F(256, D))
            check("pinsker_budget", kl*F(D, 16384)/2 < F(1, 100))
            check("net_failure", log(2*s)+D*log(9)-16*D < log(.001))
            check("log_tail", log(2*s)-16*D**2 < log(.001))
            ratio = sqrt(s)/D
            check("separated_support", s*log(1+2/(D*sqrt(s)))-ratio-ratio**2/8
                  > 3*ratio/8)
            check("coefficient", F(2*D, D+2)-1-F(1, 2) > F(3, 8))
            check("trace_variance", D*v == F(1, 128))
    bad = F(1, 1000)*2+F(4+8, 128)
    check("conditioned_tv", bad < F(96, 1000) and F(1, 10)+2*bad < F(1, 3))
    for cap, g, eps in product((4, 512, 1000, 2048, 65536),
                              (1, 100, 2**18, 2**24, 2**32),
                              (F(1, 100000), F(1, 128), F(1, 8), F(499, 1000))):
        H2 = min(cap**2, g/eps**2)
        D = min(cap, isqrt(g*eps.denominator**2)//(8*eps.numerator))
        s = min(g, 16*D**2)
        if H2 >= 512**2:
            check("blocking", D >= 32 and 256*D**2 >= H2 and
                  64*eps**2*D**2 <= s <= 16*D**2)
    # Exact small transcript comparison for factor simulation and invisible
    # directions, using a nontrivial PSD product and a rank-one perturbation.
    for d in (2, 3, 4):
        A = [[int(i == j)+i*j for i in range(d)] for j in range(d)]
        for x, y in product(product((1, -1), repeat=d), repeat=2):
            u = kron(column(x), column(y))
            check("block_simulation", mm(kron(A, A), u) ==
                  kron(mm(A, column(x)), mm(A, column(y))))
            w = column(range(1, d*d+1))
            signal = mm(mm(w, adj(w)), u)
            overlap = mm(adj(u), signal)[0][0]
            if overlap:
                check("spike_identity", norm2(signal) == norm2(w)*overlap)


def budgets():
    for q in range(2, 129):
        L = 2*q+24
        check("rank_cap", 4097*L*3**q <= 8*2**L)
        check("stage_cost", 2*4097*(L+2) <= 9000*L)
        h_over_m = F(192, 4096*L**2)
        t = F(1, 2*L)
        e = t+L*h_over_m
        for j in range(L, 0, -1):
            r = 8*L*2**j
            e += (1+F(32*L, r))*t+34*L*h_over_m
        e += 8*L*h_over_m
        check("recurrence", e <= F(1+3*L, 2*L)+F(3*(9+34*L), 64*L) < 4)
        check("induction", 10*e+2 <= 42 <= 48)
        for n in (2, 3, 4, 7, 100):
            check("base_comparison", 4*n*9 <= 8*(n+1)**2)
            for a in (1, 2):
                c = F(a*n, n+a)
                f = F(n, n+a)
                K = (f+c)**q
                check("batch_rank_cap", ceil(4096*L**2*K) <= 8*L*2**L)
                check("local_base", f+c == F((a+1)*n, n+a) and f+c/n == 1)
                for eps in (F(1, 3), F(1, 1000), F(1, 2**20), F(1, 2**80)):
                    if 64*L**3*eps**2 >= 1:
                        cost = ceil(4*K/eps**2)
                        check("direct_failure", K/(cost*eps**2)+F(1, 12) <= F(1, 3))
                    else:
                        k = 1
                        while 64*L**3*k*k*eps**2 < 1:
                            k *= 2
                        # Sum rounded batches by geometric domination.
                        final = ceil(192*K/(k*eps**2))
                        cost = (L+2)*4097*L**2*(2*k-1)*K+final
                        check("last_failure", 48*K/(k*final*eps**2)+F(1, 12) <= F(1, 3))
                    check("total_calls", (cost*eps)**2 <= 4000**2*L**3*K**2)
    for n, a in product(range(2, 6), (1, 2)):
        weights = [w for _, _, w in probes(n, a)]
        mass = sum(weights)
        units = 1 << (12*len(weights)).bit_length()
        rounded = [w*units//mass for w in weights]
        for j in range(units-sum(rounded)):
            rounded[j] += 1
        check("fair_bit_rounding", sum(rounded) == units and
              sum(abs(F(x, units)-F(w, mass)) for x, w in zip(rounded, weights))/2
              < F(1, 12))


def main():
    moments()
    for q, a in product((2, 3), (1, 2)):
        exhaustive(q, a)
    compression()
    lower_checks()
    budgets()
    for name in sorted(counts):
        print(name, counts[name])
    print("PASS", sum(counts.values()), "checks in", len(counts), "categories")


if __name__ == "__main__":
    main()
