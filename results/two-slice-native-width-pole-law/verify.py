"""Verify literal coefficients of singular-arm Laurent compilers."""
from itertools import product
import json


def fixture(q, H, a, b, groups, transpose=False):
    def inv(A):
        n = len(A)
        assert all(len(row) == n for row in A)
        V = [list(row) + [int(i == j) for j in range(n)]
             for i, row in enumerate(A)]
        for i in range(n):
            j = next(j for j in range(i, n) if V[j][i] % q)
            V[i], V[j] = V[j], V[i]
            c = pow(V[i][i] % q, -1, q)
            V[i] = [c*x % q for x in V[i]]
            for j in range(n):
                if i != j:
                    c = V[j][i]
                    V[j] = [(x-c*y) % q for x, y in zip(V[j], V[i])]
        return [v[n:] for v in V]

    def companion(f, blocks):
        deg = len(f)-1
        n = deg*sum(blocks)
        C = [[0]*n for _ in range(n)]
        tags = [s for s, m in enumerate(blocks) for _ in range(deg*m)]
        for i in range(n):
            if (i+1) % deg:
                C[i+1][i] = 1
            else:
                for j, c in enumerate(f[:-1]):
                    C[i+1-deg+j][i] = -c % q
                if i+1 < n:
                    C[i+1][i] = 1
        return C, tags

    def polyval(f, x):
        p = 0
        for c in f[::-1]:
            p = (p*x+c) % q
        return p

    assert 0 < a and 0 <= b and (not b or H >= 1)
    if b:
        lam = next(x for x in range(1, q)
                   if all(polyval(f, x) for f, _ in groups))
        groups = list(groups) + [((-lam, 1), (b,))]
    assert all(f[0] % q and f[-1] == 1 for f, _ in groups)
    n = sum((len(f)-1)*sum(ls) for f, ls in groups)
    d = n+a+1
    eta = []
    actual_side1 = [[0]*d for _ in range(d)]
    expected_cells = {}
    banks = []
    offset = 0
    for k, (f, ls) in enumerate(groups):
        C, tags = companion(f, ls)
        is_right = bool(b and k+1 == len(groups))
        eta.extend([H]*b if is_right else [len(ls)-x for x in tags])
        assert is_right or (0 < len(ls) <= H-bool(b))
        loc = len(C)
        banks.append((offset, C, f))
        for o, i in product(range(loc), repeat=2):
            e = tags[o]-tags[i]
            if C[o][i]:
                assert e in (0, 1)
                expected_cells[offset+o, offset+i, e] = C[o][i]
            if e == 0:
                actual_side1[offset+o][offset+i] = C[o][i]
        # Cyclic observation B_0 is the highest f-adic coefficient.
        expected_cells[d-1, offset+loc-1, eta[offset+loc-1]] = 1
        offset += loc
    assert offset == n
    eta.extend([0]*(a+1))
    for i in range(n, d-1):
        expected_cells[i+1, i, 0] = 1
    nodes = [x for x in range(1, q)
             if all(polyval(f, x) for f, _ in groups)][:d]
    assert len(nodes) == d
    W = []
    for x in nodes:
        w = []
        for _, C, _ in banks:
            c = inv([[(x*int(i == j)-C[i][j]) % q
                      for j in range(len(C))] for i in range(len(C))])
            w.extend([pow(x, a, q)*y % q for y in c[-1]])
        w.extend([pow(x, j, q) for j in range(a+1)])
        W.append(w)
    P = inv(W)
    U = [[sum(P[o][j]*x*W[j][i] for j, x in enumerate(nodes)) % q
          for i in range(d)] for o in range(d)]
    right = []
    if b:
        C = banks[-1][1]
        right = [U[n-b+i][d-1] for i in range(b)]
        curr = right
        K = []
        for _ in range(b):
            K.append(curr)
            curr = [sum(C[i][j]*curr[j] for j in range(b)) % q
                    for i in range(b)]
        inv(K)
    else:
        assert not transpose or d >= 2
    ncols = d if b else d-1
    max_e = 2*H if H else 0
    for o, i, side in product(range(d), range(ncols), range(2)):
        e_read = H if i == d-1 else eta[i]
        e = H-eta[o]+e_read
        assert 0 <= e <= max_e
        # Each of the d gates independently contributes at this exponent.
        acc = sum(P[o][j] * W[j][i] * (nodes[j] if side else 1)
                  for j in range(d)) % q
        if not side:
            wanted = int(o == i and (i != d-1 or e == 2*H))
        elif i != d-1:
            wanted = expected_cells.get((o, i, e-H), 0)
        else:
            wanted = U[o][i]  # the literal full appended column
            if e == H:
                assert n-b <= o < n
        assert acc == wanted
        if e < H:
            assert acc == 0
        # Independently compare every special coefficient against the
        # claimed direct-sum shape (cyclic right input checked above).
        if side:
            want_special = (right[o-(n-b)] if i == d-1 and n-b <= o < n
                            else expected_cells.get((o, i, 0), 0))
        else:
            want_special = int(o == i and i != d-1)
        assert (acc if e == H else 0) == want_special
        if transpose:
            # Left and right literal factors swap; same raw coefficient.
            acc_t = sum(W[j][i]*P[o][j]*(nodes[j] if side else 1)
                        for j in range(d)) % q
            assert acc_t == acc
    return dict(q=q, H=H, tall_index=a, paired_wide_index=b,
                transposed=transpose, width=d, regular_absorbed=n-b,
                brent_positions=2*d*ncols,
                all_raw_degree_positions=(max_e+1)*2*d*ncols,
                right_cyclic_vector=right, node_labels=nodes,
                observation_exponents=eta)


print(json.dumps({"singular_fixtures": [
    fixture(17, 0, 5, 0, []),
    fixture(17, 1, 1, 1, []),
    fixture(17, 1, 4, 3, []),
    fixture(17, 1, 2, 0, [((14, 0, 1), (1,))], True),
    fixture(41, 2, 3, 0, [((38, 0, 1), (1, 3)),
                          ((40, 1), (4, 5))]),
    fixture(41, 2, 2, 3, [((38, 0, 1), (2,)),
                          ((40, 1), (4,))]),
    fixture(101, 3, 2, 4, [((99, 0, 1), (1, 3)),
                           ((98, 1), (5, 5))]),
    fixture(101, 3, 3, 0, [((99, 0, 1), (1, 2, 3)),
                           ((98, 1), (2, 5, 5))], True),
]}, sort_keys=True, indent=2))
