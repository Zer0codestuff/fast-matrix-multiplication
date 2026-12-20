"""Private, standard-library verification of the signed witness-list reduction.

All asymptotic inequalities use exact rationals. Small instances use direct
modular counts instead of the fast thin-product data structure.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import ceil, prod
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def log_bounds(x):
    """Enclose ln(x) for x >= 1 using 2 atanh(z), with z in [0,1/3]."""
    x = Q(x)
    assert x >= 1
    if x > 2:
        k = x.numerator.bit_length() - x.denominator.bit_length()
        k -= x < 2**k
        return tuple(k*a + b for a, b in zip(log_bounds(2), log_bounds(x / 2**k)))
    z = (x - 1) / (x + 1)
    lo = 2 * sum(z**i / i for i in range(1, 41, 2))
    return lo, lo + 2*z**41 / (41*(1-z*z))


def certify_exponents():
    e, gamma = Q('0.056'), Q('0.0653')
    delta = e * gamma
    a, b = log_bounds(4)
    c, d = log_bounds(Q(20, 9))
    ratio_hi = Q('1.736107')
    assert Q('1.736106') < a/d < b/c < ratio_hi
    # Round theta upward from ratio_hi * g* to a multiple of 10^-7.
    assert (Q('0.075') * Q('0.000001') + Q('0.0000001')) / Q('1.736106') < Q('0.000001')
    assert gamma*9/(8-gamma) + Q('0.000001') < Q('0.075')
    assert Q('0.075') * ratio_hi < Q('0.131')
    entropy = lambda x, i: x*log_bounds(1/x)[i] + (1-x)*log_bounds(1/(1-x))[i]
    denom_hi = 21*log_bounds(10)[1] - Q(21, 2)*entropy(Q(1,21), 0) - 20*log_bounds(3)[0] + Q('0.075')*b
    assert a / denom_hi > Q('0.05663') > e
    q_hi = lambda x: (entropy(x, 1) + x * log_bounds(9)[1]) / a
    assert q_hi(gamma*ratio_hi) < Q('0.43469')
    assert q_hi(Q('0.131')) < Q('0.5')
    theta_lo = gamma * Q('1.736106')
    assert log_bounds(9*(1-theta_lo)/theta_lo)[1] / c < Q('5.4')
    assert Q('0.43469') + Q('5.4')/10**6 + gamma < Q('0.5')
    assert (1+gamma)*Q('5.4') < 6
    assert delta/8 < e/2
    assert 3**5 < 2**8  # Karatsuba cost exponent below 8/5
    costs = {
        "thin_preprocessing_and_false_queries": 3-delta,
        "true_queries_and_true_scans": 2 + Q(3,4) + e/2,
        "false_leaf_scans": 3-8*(delta/8),
        "prime_selection_packed": Q('2.4') + e/2*(7+9+8*Q(3,5)),
        "input_tables": 2+e,
        "pivot_recovery": 2+Q('0.70')+Q(1,4),
    }
    assert max(costs.values()) == Q('2.9963432')
    return {name: str(v) for name,v in costs.items()}


def build_tree(row, width, primes):
    """row holds exact differences. Compute potential over ALL blocks."""
    layers, potential = [], []
    for ps in primes:
        nodes, phi = [], 0
        for start in range(0, len(row), width):
            part = row[start:start+width]
            true = 0 in part
            counts = [sum(x % p == 0 for x in part) for p in ps]
            z = part.count(0)
            phi += prod(v-z for v in counts)
            nodes.append((start, len(part), all(counts), true))
        layers.append(nodes)
        potential.append(phi)
        width //= 2
    return layers, potential


def report(row, tree, cap, stats):
    """Traverse by filters alone. Ground truth is used only for the audit."""
    layers, phi = tree
    tests, true, false = ([0]*len(layers) for _ in range(3))
    hits = []
    scans = 0

    def visit(level, block):
        nonlocal scans
        if block >= len(layers[level]) or len(hits) == cap:
            return
        start, size, passed, has_hit = layers[level][block]
        tests[level] += 1
        if not passed:
            assert not has_hit
            return
        before = len(hits)
        if level+1 < len(layers):
            visit(level+1, 2*block)
            visit(level+1, 2*block+1)
        else:
            for j in range(start, start+size):
                scans += 1
                if row[j] == 0:
                    hits.append(j)
                    if len(hits) == cap:
                        break
        if has_hit:
            assert len(hits) > before
            true[level] += 1
        else:
            assert len(hits) == before
            false[level] += 1

    for block in range(len(layers[0])):
        visit(0, block)
        if len(hits) == cap:
            break
    assert hits == [i for i, x in enumerate(row) if x == 0][:cap]
    for level in range(len(layers)):
        assert true[level] <= len(hits) <= cap
        assert false[level] <= phi[level]
        if level:
            assert tests[level] <= 2*(true[level-1] + false[level-1])
    assert scans <= layers[-1][0][1] * (cap+phi[-1])
    stats["runs"] += 1
    stats["false_blocks"] += sum(false)
    stats["multiple_true_blocks_at_one_level"] += int(max(true) > 1)
    stats["partial_lists"] += int(row.count(0) > cap)
    return hits


def exhaustive():
    stats = Counter()
    # With primes 2,3 each position has five possible states. 6 passes
    # both tests falsely, and separate positions 2,3 can also pass together.
    for row in product((0, 1, 2, 3, 6), repeat=6):
        for width, depth in ((4, 1), (8, 3)):
            tree = build_tree(row, width, [(2, 3)]*(depth+1))
            for cap in range(1, 7):
                report(row, tree, cap, stats)
    assert stats["runs"] == 2 * 6 * 5**6
    return stats


def select_primes(rows, width, stats):
    """Small-scale deterministic surrogate in Saha and Ye, Lemmas 3.7-3.10."""
    pool = (101, 103, 107, 109, 113, 127, 131, 137, 139, 149)
    auxiliary = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
    # Here every nonzero difference has at most one auxiliary prime divisor.
    parts = Counter(row[i:i+width] for row in rows for i in range(0, len(row), width))
    assert all(sum(x % q == 0 for q in auxiliary) <= 1 for row in parts for x in row if x)
    chosen = []
    for _ in range(8):
        scores, actual = {}, {}
        for p in pool:
            if p in chosen:
                continue
            ps = chosen+[p]
            phi = score = 0
            for part, copies in parts.items():
                counts = [sum(x % r == 0 for x in part) for r in ps]
                phi += copies * prod(c-part.count(0) for c in counts)
                for q in auxiliary:
                    score += copies * prod(c-sum(x % (r*q) == 0 for x in part)
                                           for c,r in zip(counts,ps))
            assert 8*phi <= score <= 16*phi
            stats["prime_scores"] += 1
            stats["nonzero_potentials"] += int(phi > 0)
            scores[p], actual[p] = score, phi
        pick = min(scores, key=scores.get)
        assert actual[pick] <= 2*min(actual.values())
        chosen.append(pick)
    return chosen


def packed_check():
    """Compare the proposed packed products to the raw modular counts."""
    data = (-14, 0, 3, 5, 23, 71, 33)
    other = (18, 11, 2, 8, -9, 29, 1)
    checks = carries = 0
    for r in range(1, 4):
        for dims in product((3, 5, 6), repeat=r):
            strides = [prod(2*x for x in dims[:j]) for j in range(r)]
            for block in (1, 2, 4):
                # Tuples are ordered, repetitions allowed, and all their
                # coordinates must lie in the same block.
                groups = [range(i, min(i+block, len(data))) for i in range(0,len(data),block)]
                bits = sum(len(group)**r for group in groups).bit_length()

                def encode(values, ids):
                    offset = sum((values[i] % d)*s for i,d,s in zip(ids,dims,strides))
                    return 1 << (offset*bits)

                packed = sum(encode(data,ids)*encode(other,ids)
                             for group in groups for ids in product(group,repeat=r))
                for target in range(-10, 31):
                    total = 0
                    for flags in product((0,1), repeat=r):
                        coords = [target % d + flag*d for flag,d in zip(flags,dims)]
                        pos = sum(v*s for v,s in zip(coords,strides))
                        digit = (packed >> (pos*bits)) & ((1 << bits)-1)
                        total += digit
                        carries += int(digit > 0 and any(flags))
                    expected = sum(prod(sum((data[i]+other[i]-target) % d == 0
                                            for i in group) for d in dims) for group in groups)
                    assert total == expected
                    checks += 1
    assert carries > 0
    return {"target_checks": checks, "nonzero_wrapped_digits": carries}


def weighted_check():
    """Signed weights with ties, empty targets and fully colliding residues."""
    n, cap = 17, 5
    collision = 2*prod((101,103,107,109,113,127,131,137,139,149))
    pairs = list(product(range(n),repeat=2))
    stats = Counter()
    # Vary target independently of the optimum. The first 8 indices tie
    # in row zero and their signed sum cancels on even columns.
    A = [[i + collision*int(j >= (8 if i == 0 else i)) for j in range(n)] for i in range(n)]
    B = [[k for k in range(n)] for j in range(n)]
    J = {(i,k): i+k+collision*(0 if i == 0 else k%3) for i,k in pairs}
    U = [[(-1)**j * (2**80+i+1) for j in range(n)] for i in range(n)]
    V = [[2**75+k+1+(k%2)*j for k in range(n)] for j in range(n)]
    rows = {(i,k): tuple(A[i][j]+B[j][k]-J[i,k] for j in range(n)) for i,k in pairs}
    primes = [select_primes(rows.values(), w, stats) for w in (8,4,2)]
    ans, full = {}, {}
    for pair,row in rows.items():
        i,k = pair
        found = report(row, build_tree(row,8,primes), cap, stats)
        if len(found) < cap:
            ans[pair] = sum(U[i][j]*V[j][k] for j in found)
            stats["short"] += 1
        else:
            full[pair] = found
            stats["capped"] += 1
    while full:
        freq = Counter(j for hits in full.values() for j in hits)
        pivot = max(freq,key=freq.get)
        assert freq[pivot]*n >= cap*len(full)
        recovered = Counter()
        for j in range(n):
            left, right = defaultdict(list), defaultdict(list)
            for i in range(n):
                left[A[i][j]-A[i][pivot]].append(i)
            for k in range(n):
                right[B[pivot][k]-B[j][k]].append(k)
            for label in left.keys() & right.keys():
                # Directly expand each outer product for the small replay.
                for i,k in product(left[label],right[label]):
                    recovered[i,k] += U[i][j]*V[j][k]
        for pair in list(full):
            if pivot in full[pair]:
                ans[pair] = recovered[pair]
                del full[pair]
        stats["pivots"] += 1
    for i,k in pairs:
        expected = sum(U[i][j]*V[j][k] for j in range(n) if A[i][j]+B[j][k] == J[i,k])
        assert expected == ans[i,k]
        stats["dense_cancellations"] += int(expected == 0 and rows[i,k].count(0) > cap)
    assert min(stats[k] for k in ("short","capped","dense_cancellations","nonzero_potentials")) > 0
    return stats


if __name__ == "__main__":
    print(json.dumps({"costs": certify_exponents(), "traversal": exhaustive(),
                      "packed": packed_check(), "signed": weighted_check()}, indent=2, sort_keys=True))

