"""Exact arithmetic companion for PROOF.md. Run with python3 -B verify.py."""
import sys

if sys.flags.optimize != 0:
    raise SystemExit("Run without -O or -OO. Assertions are required.")

import ast
import struct
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path


def determinant(a):
    rows = [list(row) for row in a]
    sign = last = 1
    for i in range(len(rows)):
        k = next((k for k in range(i, len(rows)) if rows[k][i]), None)
        if k is None:
            return 0
        if k != i:
            rows[i], rows[k] = rows[k], rows[i]
            sign *= -1
        pivot = rows[i][i]
        for j in range(i + 1, len(rows)):
            for h in range(i + 1, len(rows)):
                num = pivot * rows[j][h] - rows[j][i] * rows[i][h]
                assert num % last == 0
                rows[j][h] = num // last
        last = pivot
    return sign * last


def principal(a, indices):
    return [[a[i][j] for j in indices] for i in indices]


def positive(a):
    return all(determinant(principal(a, range(k))) > 0 for k in range(1, len(a)+1))


def rational_frames():
    # Projector of a full-spark rational frame, using no square roots.
    for p, m in [(2, 2), (3, 5), (4, 4), (4, 6), (5, 5)]:
        n = p + m
        rows = [[(i+1)**j * (1+i%3) for j in range(p)] for i in range(n)]
        gram = [[sum(x*y for x,y in zip(a,b)) for b in rows] for a in rows]
        bases = list(combinations(range(n), p))
        raw = {b: determinant(principal(gram,b)) for b in bases}
        total = sum(raw.values())
        assert min(raw.values()) > 0
        q = [dict() for _ in range(p+1)]
        for b, value in raw.items():
            for j in range(p+1):
                for sub in combinations(b,j):
                    q[j][sub] = q[j].get(sub,0) + value
        z = [sum(x*x for x in d.values()) for d in q]
        assert z[0] == total**2
        # Independently recover the second trace moment by complementary minors.
        tr2 = 0
        for b in bases:
            t = sum(q[p-1][sub] for sub in combinations(b,p-1))
            e = sum(q[p-2][sub] for sub in combinations(b,p-2))
            tr2 += t*t - 2*raw[b]*e
        assert tr2 == (m-p+2)*z[p-1]+2*z[p-2]
        bounds = lower(p,m)
        for k in range(1,p+1):
            s = p-k
            b = Q((s+1)*z[s+1], k*k*z[s])
            assert b >= bounds[k]
            if k < 2:
                continue
            h = (k-1)*(k+2)//2
            for sub, denom in q[s].items():
                rem = sorted(set(range(n))-set(sub))
                lengths = [q[s+1][tuple(sorted(sub+(j,)))] for j in rem]
                norm2 = 2*sum(q[s+2][tuple(sorted(sub+pair))]**2
                              for pair in combinations(rem,2))
                N = m+k
                assert sum(lengths) == k*denom
                assert norm2*N*N*h >= (k-1)**2 * (
                    2*N*h*sum(x*x for x in lengths)-(h-1)*(k*denom)**2)
        print(f"n={n} p={p}: all {len(bases)} bases, trace and compression checks passed")


def lower(p, m):
    b = {p:Q(1,m+p)}
    for k in range(p,1,-1):
        N = m+k
        h = (k-1)*(k+2)//2
        b[k-1] = max(Q(1,N-1),Q(2,N)-Q(h-1,h*N*N)/b[k])
    return b


def algebra():
    # Polynomial identity by tensor grid interpolation. Bounds on individual
    # degrees for x,y and for p,m are 2,2 and 2,1 respectively.
    for x in range(3):
        for y in range(3):
            z = -x-y
            assert -8*(x*y+y*z+z*x) == 4*(x*x+y*y+z*z)
    for p in (2,3,4):
        for m in (5,6):
            for f,g in [(0,0),(1,0),(0,1)]:
                trace = p+2*f+p*m+(p+m-2)*f+2*g
                assert trace == (m-p+2)*(p+f)+2*(comb(p,2)+(p-1)*f+g)
            assert 2*(m-p+2)+(p-2)*(m+2) == p*m
            # Cleared substitution from (2) to (4), affine in 1/L2.
            for u in (1,2):
                assert ((p-1)*((p-1)*(m-p+2)+(p-2)*(p-1)*u/ Q(2))
                        == (p-1)**2*(m-p+2+(p-2)*u/Q(2)))
    H = {32:Q(1)}
    for k in range(32,1,-1):
        h = (k-1)*(k+2)//2
        H[k-1] = 2-Q(h-1,h)/H[k]
        assert H[k-1] >= 1
    assert 2*H[1]*H[2]*Q(6879,10000)**4 > 1
    print("Asymptotic fourth-power comparison passed at K=32")


def lift_checks():
    # Scalar Schur complement with rational C=(3,4)/5, a=(4,-3)/5.
    # Parent U=(3,4)/5. For each of six lifted bases compare to Sylvester.
    a,c = [4,-3],[3,4]
    rows = [[u*a[j],5*c[j]*(i==0),5*c[j]*(i==1)]
            for i,u in enumerate((3,4)) for j in range(2)]
    assert [[sum(v[i]*v[j] for v in rows) for j in range(3)]
            for i in range(3)] == [[625*int(i==j) for j in range(3)] for i in range(3)]
    def f(indices,t):
        x = Q(sum(a[j]**2 for j in indices),25)-t
        y = Q(sum(c[j]**2 for j in indices),25)-t
        z = Q(sum(a[j]*c[j] for j in indices),25)
        return x-z*z/y if y>0 else None
    for s in range(101):
        t = Q(s,100)
        low = [f([i],t) for i in range(2)]
        high = f([0,1],t)
        ok = False
        for chosen in combinations(range(4),3):
            gram = [[100*sum(rows[k][i]*rows[k][j] for k in chosen)
                     -625*s*(i==j) for j in range(3)] for i in range(3)]
            test = positive(gram)
            ok |= test
            missing, = set(range(4))-set(chosen)
            l = low[1-missing%2]
            g = Q([16,9][missing//2],25)
            assert test == (high is not None and l is not None and g*high+(1-g)*l>0)
        valid = [l for l in low if l is not None]
        assert ok == bool(valid and high is not None and high+Q(9,16)*max(valid)>0)
    # Check the composition threshold and both port alternatives after clearing p.
    for p in (Q(1,5),Q(2,5),Q(3,5)):
        for t in (Q(1),Q(2)):
            assert t/(1-p)-t == t*p/(1-p)
            for l in (-1,-2):
                assert (1-p)*(l+t*p/(1-p)) == p*(t-l)+l
    print("Lift check passed for 6 selections at 101 rational thresholds")


def saved_search():
    # The binary64 matrices are read as exact dyadic rationals, then whitened
    # implicitly by a Gram congruence. No NumPy installation is needed.
    for n,p,expected in [(8,3,3),(8,4,1),(9,3,1),(9,4,1),(10,4,1),
                         (10,5,1),(12,4,28),(12,6,44)]:
        data = Path(__file__).with_name(f"best{n}_{p}.npy").read_bytes()
        assert data[:8] == b"\x93NUMPY\x01\x00"
        end = 10+int.from_bytes(data[8:10],"little")
        assert ast.literal_eval(data[10:end].decode()) == {
            "descr":"<f8","fortran_order":False,"shape":(n,p)}
        entries = [v.as_integer_ratio() for v in struct.unpack(f"<{n*p}d",data[end:])]
        scale = max(b for a,b in entries)
        assert all(scale%b == 0 for a,b in entries)
        flat = [a*(scale//b) for a,b in entries]
        rows = [flat[i*p:(i+1)*p] for i in range(n)]
        def gram(ids):
            return [[sum(rows[k][i]*rows[k][j] for k in ids)
                     for j in range(p)] for i in range(p)]
        all_rows = gram(range(n))
        assert positive(all_rows)
        wins = 0
        for ids in combinations(range(n),p):
            sel = gram(ids)
            wins += positive([[n*sel[i][j]-all_rows[i][j] for j in range(p)]
                              for i in range(p)])
        assert wins == expected > 0
        print(f"Saved ({n},{p}): {wins}/{comb(n,p)} strictly good subsets")


if __name__ == "__main__":
    algebra()
    rational_frames()
    lift_checks()
    saved_search()
    print("PASS")
