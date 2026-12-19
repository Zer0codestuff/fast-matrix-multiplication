"""Exact local projector identities and deterministic block construction for SCHATTEN.md."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "neon-stability-theorem"))
import verify_all as ref


def orientation(code):
    """Three permutations and three sign bits, all in trace order."""
    bits = [(code >> i) & 1 for i in range(6)]
    perm = [[b, 1-b] for b in bits[:3]]
    signs = [[1, 1-2*b] for b in bits[3:]]
    return ref.apply_sym_square(ref.strassen_2x2()[-1], 2, *perm, *signs)


def local(code):
    terms = orientation(code)
    assert ref.verify_brent(2, 2, 2, terms) == 64
    assert sum(len(u)+len(v)-2 for _, u, v, _ in terms) == 10
    assert sum(len(w) for _, _, _, w in terms)-4 == 8
    # Object arrays keep all products in Python integer arithmetic.
    result = np.empty((6, 7, 8, 8), dtype=object)
    for r, (weight, *forms) in enumerate(terms):
        assert weight == 1
        legs = [np.array([leg.get(i, 0) for i in range(4)], dtype=object).reshape(2, 2)
                for leg in forms]
        for j in range(3):
            u, v, w = legs[j:]+legs[:j]
            # w w^T and w^T w are a common scalar times projections.
            lam = 1 if r == 0 else (w*w).sum()
            assert (u*u).sum()*(v*v).sum()*lam == 4
            for side, (leg, gram) in enumerate(((u, w@w.T), (v, w.T@w))):
                assert np.array_equal(gram@gram, lam*gram)
                scale = (leg*leg).sum()*lam
                assert 4 % scale == 0
                p = (4//scale)*np.kron(np.outer(leg, leg), gram)
                assert np.array_equal(p.T, p) and np.array_equal(p@p, 4*p)
                assert np.trace(p) == (8 if r == 0 else 4)
                result[2*j+side, r] = p
    return result


def frames():
    p = np.stack([local(code) for code in range(64)])
    summed = p.sum(axis=(0, 2))
    for matrix in summed:
        assert np.array_equal(matrix, 64*4*np.eye(8, dtype=object))
    print("64 exact formulas, 2688 scaled projectors, six identity averages")
    return p


def moment(a, k):
    """Sum trace powers over the six families."""
    if k == 1:
        return np.trace(a, axis1=-2, axis2=-1).sum()
    while k > 2:
        a = a@a
        k //= 2
    return (a*a).sum()


def choose(n, p, scale=4):
    """Reference algorithm. Dense matrices have order 8**n."""
    k = 1 << (n-1).bit_length()
    prefixes = {(): np.ones((6, 1, 1), dtype=object)}
    choices = {}
    eye = np.eye(8, dtype=object)
    local_sum = p.sum(axis=2)
    for j in range(n):
        # All six matrices share this integer denominator.
        den = 7*k*(j+1)*(j+2)*scale**(j+1)
        old = np.kron(sum(prefixes.values()), eye)
        matrix = den*np.eye(8**(j+1), dtype=object)[None, :, :] + scale*(j+2)*old
        score = moment(matrix, k)
        children = {}
        for path, z in sorted(prefixes.items()):
            # np.kron on the last two axes only, keeping families separate.
            def extend(x):
                return np.stack([np.kron(a, b) for a, b in zip(z, x, strict=True)])
            best_score, best, chosen = None, None, None
            total = 0
            remaining = matrix - scale*(j+2)*np.kron(z, eye)
            for code, local_frame in enumerate(local_sum):
                trial = remaining + (j+1)*extend(local_frame)
                cost = moment(trial, k)
                total += cost
                if best_score is None or cost < best_score:
                    best_score, best, chosen = cost, code, trial
            assert total <= 64*score
            choices[path] = best
            score, matrix = best_score, chosen
            for r in range(7):
                children[path+(r,)] = extend(p[best, :, r])
        prefixes = children
        assert np.array_equal(matrix, den*np.eye(8**(j+1), dtype=object)[None, :, :]
                              + (j+1)*sum(prefixes.values()))
        assert Q(score, den**k) <= 6*8**(j+1)*(1+Q(1, 7*k))**k
    return choices


def replay(n, choices):
    from verify_execution_exact import matmul_ref, mul_block_fsm, rand_mat
    rows = {path: orientation(code) for path, code in choices.items()}
    trans = {path: [path+(r,) for r in range(7)] for path in rows}
    a, b = rand_mat(2**n, 789), rand_mat(2**n, 1011)
    counts = {"mults": 0, "adds": 0}
    assert mul_block_fsm(a, b, (), 2, rows, trans, counts) == matmul_ref(a, b)
    assert counts == {"mults": 7**n, "adds": 6*(7**n-4**n)}
    print("Schatten block replay:", 2**n, counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    projectors = frames()
    for depth in (1, 2):
        schedule = choose(depth, projectors)
        print("Breadth-first orientation codes:", list(schedule.values()))
        replay(depth, schedule)
