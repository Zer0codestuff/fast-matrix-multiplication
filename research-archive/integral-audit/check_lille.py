"""Download only public Lille data and check a physical basis invariant."""

if not __debug__:
    raise RuntimeError("Enable Python assertions")
import re, bz2, subprocess, hashlib, math, itertools
from fractions import Fraction
import numpy as np


def check_lille(shape, rank, digest):
    a, b, c = shape
    name = "x".join(map(str, shape))
    raw = subprocess.check_output(
        [
            "curl",
            "-fsSL",
            "--max-time",
            "30",
            "https://fmm.univ-lille.fr/" + name + "_LRP.mpl.bz2",
        ]
    )
    assert hashlib.sha256(raw).hexdigest() == digest
    s = bz2.decompress(raw).decode().split("LRP:=")[1]
    matrices = []
    for m, n, src in re.findall(r"Matrix\((\d+),\s*(\d+),\s*(\[.*?\])\)", s, re.S):
        assert re.fullmatch(r"[\d\s,\[\]/+-]+", src)
        f = [8 * Fraction(v) for v in re.findall(r"[+-]?\d+(?:/\d+)?", src)]
        assert all(v.denominator == 1 and abs(v) <= 256 for v in f)
        matrices.append(
            np.array([int(v) for v in f], dtype=np.int64).reshape(int(m), int(n))
        )
    U, V, W = matrices
    assert [q.shape for q in matrices] == [(rank, a * b), (rank, b * c), (a * c, rank)]

    def tr(x, p, q, order):
        return x.reshape(-1, q, p).transpose(0, 2, 1) if order else x.reshape(-1, p, q)

    def valid(A, B, C):
        A = A.reshape(rank, -1)
        B = B.reshape(rank, -1)
        C = C.reshape(rank, -1)
        for u in range(a * b):
            i, j = divmod(u, b)
            live = A[:, u] != 0
            actual = B[live].T @ (A[live, u, None] * C[live])
            actual[j * c : (j + 1) * c, i * c : (i + 1) * c] -= 512 * np.eye(
                c, dtype=np.int64
            )
            if np.any(actual):
                return False
        return True

    assert rank * 256**3 < 2**62
    ok = []
    for i, j, k in itertools.product((0, 1), repeat=3):
        A = tr(U, a, b, i)
        B = tr(V, b, c, j)
        C = tr(W.T, a, c, k)
        if valid(A, B, C):
            ok.append((A, B, C.transpose(0, 2, 1), (i, j, k)))
    print(name, "valid input/input/output layouts", [v[3] for v in ok])
    assert len(ok) == 1
    A, B, C, _ = ok[0]
    content = [
        math.prod(math.gcd(*v.flatten().tolist()) for v in term)
        for term in zip(A, B, C)
    ]
    print(name, "terms with fractional content", sum(g % 512 != 0 for g in content))
    assert all(g % 512 for g in content)
    witness = False
    for j in range(3):
        # Trace of a two-word product at this vertex, with exact Python integers.
        X, Y, Z = [np.asarray(t, dtype=object) for t in (A, B, C)]
        M = X @ Y @ Z
        for h in range(rank):
            r = np.sum(M[h].T * M, axis=(1, 2))
            ix = np.flatnonzero(r % (512**2))
            if len(ix):
                t = int(ix[0])
                witness = True
                print(
                    "vertex",
                    j,
                    "zero-based slots",
                    h,
                    t,
                    "trace",
                    Fraction(int(r[t]), 512**2),
                )
                break
        A, B, C = B, C, A
    assert witness


check_lille(
    (8, 8, 8), 336, "d633edcc467a4bde1acfc0936880daf1d71fa7f2716c5c81d29999c830f0d4a2"
)
check_lille(
    (8, 12, 12), 720, "3093275b7b61a396c5e653d6bbefacfde253e4d438deadf2b5f4b44e7205b9a6"
)
