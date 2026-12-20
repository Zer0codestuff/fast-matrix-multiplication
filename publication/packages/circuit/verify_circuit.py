"""Reconstruct the three linear maps, then run all elementary pairs through the circuit."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def evaluate(stage, data):
    # Signed, one-based references. Each binary sum appends a register.
    regs = [0, *data]
    def read(j):
        if type(j) is not int or not 1 <= abs(j) < len(regs):
            raise ValueError("Invalid reference")
        return regs[j] if j > 0 else -regs[-j]
    for x, y in stage["gates"]:
        regs.append(read(x) + read(y))
    return [read(j) for j in stage["outputs"]]


def basis(stage):
    n = stage["inputs"]
    return [evaluate(stage, [int(i == j) for j in range(n)]) for i in range(n)]


def main():
    raw = (HERE / "rebased313.json").read_bytes()
    spec = json.loads(raw)
    require(spec["n"] == [7, 7, 9] and spec["m"] == 313, "format")
    tape = (HERE / "schedule.json").read_bytes()
    stages = json.loads(tape)
    require([s["inputs"] for s in stages] == [49, 63, 313], "inputs")
    require([len(s["outputs"]) for s in stages] == [313, 313, 63], "outputs")
    counts = [len(s["gates"]) for s in stages]
    require(counts == [335, 367, 566], "schedule length")
    left, right, W = map(basis, stages)
    U, V = [[list(row) for row in zip(*M)] for M in (left, right)]
    for name, rows in zip("uvw", (U, V, W)):
        require(rows == spec[name], "factor mismatch " + name)
        require(all(any(r) and all(type(x) is int and abs(x) <= 1 for x in r)
                    for r in spec[name]), "invalid ternary term")
    direct = [sum(sum(x != 0 for x in r)-1 for r in rows) for rows in (U, V, zip(*W))]
    for a, X in enumerate(left):
        i, j = divmod(a, 7)
        for b, Y in enumerate(right):
            h, k = divmod(b, 9)
            result = evaluate(stages[2], [x*y for x, y in zip(X, Y)])
            for c, value in enumerate(result):
                require(value == int(j == h and c == 7*k+i), (a, b, c))
    print(json.dumps(dict(factor_sha256=hashlib.sha256(raw).hexdigest(),
                          schedule_sha256=hashlib.sha256(tape).hexdigest(),
                          active_products=313, signed_additions=counts,
                          total=sum(counts), direct_additions=direct,
                          elementary_pairs=3087, equations=194481, violations=0), indent=2))


if __name__ == "__main__":
    main()
