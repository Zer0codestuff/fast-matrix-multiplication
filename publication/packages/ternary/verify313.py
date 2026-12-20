"""Python 3.10+, no dependencies. The W coordinate k*7+i represents output (i,k)."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def check(name, cap):
    raw = (HERE / name).read_bytes()
    obj = json.loads(raw)
    require(obj["n"] == [7, 7, 9] and obj["m"] == 313, "format")
    U, V, W = [obj[t] for t in "uvw"]
    for rows, size in zip((U, V, W), (49, 63, 63)):
        require(len(rows) == 313, "product count")
        for row in rows:
            require(len(row) == size and any(row), "degenerate factor")
            require(all(type(x) is int and abs(x) <= cap for x in row), "coefficient")

    # Evaluate on all elementary input pairs and check every output.
    for a in range(49):
        i, j = divmod(a, 7)
        slice_a = [[0] * 63 for _ in range(63)]
        for u, v, w in zip(U, V, W):
            if u[a]:
                out = [(c, u[a] * x) for c, x in enumerate(w) if x]
                for b, y in enumerate(v):
                    if y:
                        for c, z in out:
                            slice_a[b][c] += y * z
        for b, row in enumerate(slice_a):
            h, k = divmod(b, 9)
            for c, value in enumerate(row):
                require(value == int(j == h and c == 7*k+i), (a, b, c))
    costs = [sum(sum(x != 0 for x in r)-1 for r in rows)
             for rows in (U, V, zip(*W))]
    return dict(file=name, sha256=hashlib.sha256(raw).hexdigest(),
                active_products=313, equations=194481, violations=0,
                max_abs=max(abs(x) for rows in (U, V, W) for row in rows for x in row),
                direct_additions_excluding_scalar_costs=costs)


if __name__ == "__main__":
    print(json.dumps([check("integer313.json", 3), check("ternary313.json", 1)], indent=2))
