"""Audit selected, immutable public comparators, with no private inputs."""

import hashlib
import json
import subprocess
import numpy as np

if not __debug__:
    raise RuntimeError("Enable Python assertions")


def public(path, sha=None):
    url = "https://raw.githubusercontent.com/" + path
    content = subprocess.check_output(["curl", "-fsSL", "--max-time", "50", url])
    if sha:
        assert hashlib.sha256(content).hexdigest() == sha
    return json.loads(content)


perminov = "dronperminov/FastMatrixMultiplication/8e63d7055ba069f383fd67d16b3e4ac46bfc4828/schemes/"
solven = "solven-eu/matmulcatalog/55b8649e3adefbeb9c754118341cd7b3c5b77b74/docs/"
status = public(perminov + "status.json")
catalog = public(
    solven + "catalog.json",
    "2876c81a05b0849c77c4fb5fea5d409984ad0788d1981798e8017e441a527c9c",
)
for shape, rank, digest in [
    (
        (8, 8, 8),
        343,
        "f74cbadefd5c6bbbae360fc1d6fef07b1b8b85437a547c697dfa55599e5beacd",
    ),
    (
        (8, 12, 12),
        735,
        "5dd453dee5a113a0637dcbe1428ab0b61b5a205acdbe5462f9971585bad398b0",
    ),
]:
    name = "x".join(map(str, shape))
    rows = [
        z
        for z in catalog["schemes"]
        if sorted(z.get("format", [])) == list(shape)
        and not z.get("commutative")
        and "Z" in z.get("fields", [])
    ]
    assert min(z["rank"] for z in rows) == rank == status[name]["ranks"]["Z"]
    print(
        name,
        "Solven minimum among matching Z entries",
        rank,
        "Perminov",
        status[name]["ranks"],
    )
    x = public(perminov + f"results/ZT/{name}_m{rank}_ZT.json", digest)
    assert x["m"] == rank and x["n"] == list(shape) and not x["z2"]
    a, b, c = shape
    U, V, W = [np.array(x[k], dtype=object) for k in "uvw"]
    assert (
        U.shape == (rank, a * b)
        and V.shape == (rank, b * c)
        and W.shape == (rank, a * c)
    )
    for f in U, V, W:
        assert all(type(v) is int and abs(v) <= 1 for v in f.flat)
        assert all(any(row) for row in f)
    W = W.reshape(rank, c, a).transpose(0, 2, 1).reshape(rank, a * c)
    for i in range(a):
        for j in range(b):
            u = U[:, i * b + j]
            live = u != 0
            actual = V[live].T @ (u[live, None] * W[live])
            actual[j * c : (j + 1) * c, i * c : (i + 1) * c] -= np.eye(c, dtype=object)
            assert not np.any(actual)
    print(
        "PASS",
        name,
        rank,
        "strict signed integer products",
        (a * b * c) ** 2,
        "coefficients",
    )
