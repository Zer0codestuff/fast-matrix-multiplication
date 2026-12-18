"""Generate exact rectangular multiplication tensors by imposing linear constraints.

The upstream square generator is an external, SHA-256 pinned input. Indexing
is cyclic: U, V, W have shapes (m,n), (n,p), (p,m), in row-major order.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import importlib.util
import itertools
import math
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

import numpy as np

LITA_REV = "1486ce42b393f689f509ecd79717f8bc98a9d57b"
LITA_SHA = "a0c08a59711df85cfb0e84289d5f940bad6c88dcfc27d399c227429279b75c35"
ODD_SHA = "674f39fdfa4c39d07de53e42f720798ffc09d4ea4c44a0efd90f10eaf0567418"
I64_MAX = (1 << 63) - 1


def require(cond, message):
    if not cond:
        raise ArithmeticError(message)


def read_lita(path, odd=False):
    name = "lita_odd" if odd else "lita"
    if hashlib.sha256(path.read_bytes()).hexdigest() != (ODD_SHA if odd else LITA_SHA):
        raise ValueError(f"Expected scripts/{name}.py at khoruzhii/lita {LITA_REV}")
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def basis(d):
    """Integer dual changes of basis. Both directions preserve sparsity."""
    s = np.eye(d, dtype=np.int64)
    s[-1, :-1] = -1
    t = 2 * np.eye(d, dtype=np.int64) - s.T
    z = np.zeros_like(s)
    p = np.block([[s, t], [z, -t]])
    q = np.block([[t, z], [t, -s]])
    require(np.array_equal(p.T @ q, np.eye(2*d)), "nondual basis")
    return p, q


def odd_basis(n):
    """Include the defect direction as the final column of Q."""
    d = n // 2
    t = d - 2
    p, q = basis(d)
    p = np.insert(p, d, 0, axis=0)*t
    q = np.insert(q, d, 0, axis=0)
    p = np.column_stack([p, np.zeros(n, dtype=np.int64)])
    p[d, d-1] = 1
    p[d, -1] = -1
    q = np.column_stack([q, np.ones(n, dtype=np.int64)])
    q[d, -1] = -t
    require(np.array_equal(p.T @ q, t*np.eye(n, dtype=np.int64)), "odd duality")
    return p, q


def magnitude(a):
    return max(abs(int(a.min())), abs(int(a.max())))


def independent_columns(rows):
    """Choose a nonsingular minor of a rectangular full-row-rank matrix."""
    m, n = rows.shape
    require(0 < m <= n, "invalid number of pivots")
    if m == n:
        return list(range(n))
    a = [[Fraction(int(x)) for x in row] for row in rows]
    cols = []
    for j in range(n):
        i = len(cols)
        p = next((h for h in range(i, m) if a[h][j]), None)
        if p is None:
            continue
        cols.append(j)
        a[i], a[p] = a[p], a[i]
        for h in range(i+1, m):
            c = a[h][j] / a[i][j]
            if c:
                a[h] = [x - c*y for x, y in zip(a[h], a[i])]
        if len(cols) == m:
            return cols
    raise ArithmeticError("dependent pivot rows")


def scaled_inverse(m):
    """Return integers L,J with M J = L I. Use exact Gauss-Jordan."""
    n = len(m)
    require(m.shape == (n, n), "expected a square pivot block")
    a = [[Fraction(int(x)) for x in row] + [Fraction(j == i) for j in range(n)]
         for i, row in enumerate(m)]
    for j in range(n):
        k = next((k for k in range(j, n) if a[k][j]), None)
        require(k is not None, "singular constraints")
        a[j], a[k] = a[k], a[j]
        p = a[j][j]
        a[j] = [x / p for x in a[j]]
        for k in range(n):
            if k != j and a[k][j]:
                c = a[k][j]
                a[k] = [x - c*y for x, y in zip(a[k], a[j])]
    den = math.lcm(*(x.denominator for row in a for x in row[n:]))
    inv = np.array([[int(x * den) for x in row[n:]] for row in a], dtype=np.int64)
    require(n * magnitude(m) * magnitude(inv) <= I64_MAX, "inverse check overflow")
    require(np.array_equal(m @ inv, den * np.eye(n, dtype=np.int64)), "invalid inverse")
    return den, inv


@dataclass
class Scheme:
    factors: list[np.ndarray]
    weights: list[Fraction]
    ids: np.ndarray

    @property
    def shape(self):
        return tuple(a.shape[1] for a in self.factors)

    @property
    def rank(self):
        return len(self.weights)

    def cut(self, axis, coordinate, side, pivots):
        """Suppress one coordinate of a shared space, using chosen pivots.

        Directly remove the coordinate in X. On the other side Y, the
        discarded coordinate is free to be any linear function of the
        remaining entries. Solve for it so the pivot forms vanish. Transpose
        the two incident factors when filling a column instead of a row.
        """
        require(side in ("row", "col") and axis in range(3), "invalid cut")
        x, y = (axis - 1) % 3, axis
        if side == "col":
            x, y = y, x
        X, Y = self.factors[x], self.factors[y]
        if side == "col":
            X, Y = X.transpose(0, 2, 1), Y.transpose(0, 2, 1)
        require(0 <= coordinate < X.shape[2] == Y.shape[1], "invalid coordinate")
        leave = np.arange(Y.shape[1]) != coordinate
        direct = X[:, :, leave]
        b = Y[:, coordinate, :]
        positions = {int(k): i for i, k in enumerate(self.ids)}
        p = [positions[j] for j in pivots]
        cols = independent_columns(b[p])
        den, inv = scaled_inverse(b[p][:, cols])
        flat = Y.reshape(self.rank, -1)
        bridge_bound = len(p) * magnitude(inv) * magnitude(flat[p])
        require(bridge_bound <= I64_MAX, "constraint map overflow")
        bridge = inv @ flat[p]
        bound = den*magnitude(flat) + len(p)*magnitude(b)*magnitude(bridge)
        require(bound <= I64_MAX, "substitution overflow")
        updated = (den * flat - b[:, cols] @ bridge).reshape(Y.shape)
        require(not updated[:, coordinate, cols].any(), "uneliminated coordinate")
        require(not updated[p].any(), "uneliminated pivot")
        updated = updated[:, leave, :]
        alive = np.any(direct, axis=(1, 2))
        keep = alive & np.any(updated, axis=(1, 2))
        f = [a[keep] if i not in (x, y) else None for i, a in enumerate(self.factors)]
        f[x], f[y] = direct[keep], updated[keep]
        if side == "col":
            f[x], f[y] = f[x].transpose(0, 2, 1), f[y].transpose(0, 2, 1)
        div = np.gcd.reduce(f[y], axis=(1, 2))
        f[y] //= div[:, None, None]
        weights = [self.weights[i] * Fraction(int(g), den)
                   for i, g in zip(np.flatnonzero(keep), div)]
        result = Scheme(f, weights, self.ids[keep])
        return result, (int((~alive).sum()), int((alive & ~keep).sum()))

    def write(self, path):
        """Write primitive sparse integer forms with one rational weight per term."""
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("wb") as file, gzip.GzipFile(
                filename="", fileobj=file, mode="wb", mtime=0, compresslevel=6) as out:
            out.write((" ".join(map(str, ["FMMQ1", *self.shape, self.rank]))+"\n").encode())
            for scale, *rows in zip(self.weights, *self.factors, strict=True):
                record = [scale.numerator, scale.denominator]
                for matrix in rows:
                    flat = matrix.ravel()
                    idx = np.flatnonzero(flat)
                    require(len(idx), "zero form")
                    record.append(len(idx))
                    record.extend(np.column_stack((idx, flat[idx])).ravel().tolist())
                out.write((" ".join(map(str, record))+"\n").encode("ascii"))


def square_terms(upstream, n):
    if n % 2:
        coordinates = upstream._Coordinates(n)
        views = (upstream._View(coordinates),)*3
        for family in (upstream._triangle_terms, upstream._edge_terms,
                       upstream._vertex_terms, upstream._boundary_terms,
                       upstream._center_terms, upstream._column_correction_terms):
            for term in family(coordinates, views):
                if all(term):
                    yield [(x, coordinates.grid) for x in term]
        return
    lift = upstream._Lift(n)
    for family in (upstream._triangles, upstream._ordinary_edges,
                   upstream._boundary_edges, upstream._center):
        for term in family(lift):
            yield [(x.numerators, x.denominator) for x in term]


def square(upstream, n):
    rank = upstream.lita_odd_rank(n) if n % 2 else upstream.lita_rank(n)
    out = [np.zeros((rank, n*n), dtype=np.int64) for _ in range(3)]
    weights = []
    scale = n//2 - 2 if n % 2 else 1
    for term in square_terms(upstream, n):
        w = Fraction(1, scale**3)
        for (f, denominator), a in zip(term, out, strict=True):
            g = math.gcd(*f.values())
            require(g > 0, "zero source factor")
            a[len(weights), list(f)] = [v//g for v in f.values()]
            w *= Fraction(g, denominator)
        weights.append(w)
    require(len(weights) == rank, "source rank mismatch")
    p, q = odd_basis(n) if n % 2 else basis(n//2)
    for i, a in enumerate(out):
        require(n*n*magnitude(a)*magnitude(p)*magnitude(q) <= I64_MAX,
                "basis change overflow")
        out[i] = p.T @ a.reshape(rank, n, n) @ q
        if n % 2:
            div = np.gcd.reduce(out[i], axis=(1, 2))
            out[i] //= div[:, None, None]
            weights = [w * int(g) for w, g in zip(weights, div, strict=True)]
    return Scheme(out, weights, np.arange(rank))


def pivots(n, r=2, anchor=0):
    """Select two sets of n constraints by their original LITA term numbers."""
    d = n//2
    require(2 <= r < d-1 and 0 <= anchor < d and anchor != r, "invalid index")
    off = 16*math.comb(d+1, 3)
    left, right = [], []
    for i, j in itertools.combinations(range(d), 2):
        for a, b in ((i, j), (j, i)):
            if a == r:
                left.extend([off, off+4])
                if b == anchor:
                    right.append(off+7)
            if b == r:
                right.extend([off+2, off+5])
                if a == anchor:
                    left.append(off)
            off += 6 if (a, b) == (0, 1) else 12
    left.append(off + r*26 + 12)
    right.append(off + r*26 + 13)
    require(len(left) == len(right) == n, "invalid pivot counts")
    return left, right


def merge_anchor(scheme, n, r, anchor):
    """Combine the two terms with equal first and third forms after both cuts."""
    d = n // 2
    off = 16 * math.comb(d+1, 3)
    locations = {}
    for i, j in itertools.combinations(range(d), 2):
        for a, b in ((i, j), (j, i)):
            if (a, b) in ((anchor, r), (r, anchor)):
                locations[a] = off + (11 if a == anchor else 5)
            off += 6 if (a, b) == (0, 1) else 12
    positions = {int(k): i for i, k in enumerate(scheme.ids)}
    x, y = positions[locations[anchor]], positions[locations[r]]
    u, v, w = scheme.factors
    require(np.array_equal(u[x], u[y]) and np.array_equal(w[x], w[y]),
            "anchor pair differs")
    left, right = scheme.weights[x], scheme.weights[y]
    den = math.lcm(left.denominator, right.denominator)
    a, b = int(left*den), int(right*den)
    require(abs(a)*magnitude(v[x]) + abs(b)*magnitude(v[y]) <= I64_MAX,
            "anchor merge overflow")
    row = a*v[x] + b*v[y]
    g = int(np.gcd.reduce(row.ravel()))
    require(g > 0, "anchor sum vanished")
    keep = np.arange(scheme.rank) != x
    weights = scheme.weights.copy()
    weights[y] = Fraction(g, den)
    del weights[x]
    factors = [f[keep] for f in scheme.factors]
    factors[1][y - int(x < y)] = row // g
    return Scheme(factors, weights, scheme.ids[keep])


def primary(source, r=2, anchor=0):
    n = source.shape[0]
    d = n//2
    a, b = pivots(n, r, anchor)
    first, count = source.cut(0, d+r, "row", a)
    require(count == (3*d-1, 4*d+1), f"unexpected first savings {count}")
    yield first
    second, count = first.cut(0, r, "col", b)
    require(count == (4*d, 5*d), f"unexpected second savings {count}")
    yield second
    yield merge_anchor(second, n, r, anchor)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", type=int, nargs="+", help="Even square sizes for primary cuts")
    parser.add_argument("--lita", type=Path, default=Path(".local/ref/lita.py"))
    parser.add_argument("--out", type=Path, default=Path(".local/primary"))
    parser.add_argument("--base", action="store_true")
    args = parser.parse_args()
    mod = read_lita(args.lita)
    for n in args.sizes:
        if n % 2:
            parser.error("Use replay.py for odd squares")
        square_scheme = square(mod, n)
        for scheme in itertools.chain([square_scheme] if args.base else [], primary(square_scheme)):
            name = "x".join(map(str, scheme.shape)) + f"_m{scheme.rank}_Q.txt.gz"
            path = args.out / name
            scheme.write(path)
            print(path, hashlib.sha256(path.read_bytes()).hexdigest(), flush=True)


if __name__ == "__main__":
    main()
