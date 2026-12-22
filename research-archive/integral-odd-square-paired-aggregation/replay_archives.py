#!/usr/bin/env python3
"""Replay the eight frozen ordered integer tapes without source catalogues or NumPy."""
import gzip
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
PAC = (
    (19, 4033, "certificate-odd-family", 4045,
     "c78e765805e0a336fc8bce6f69a9b031678f22ed9ab3fb8920a5660907024d5e",
     "51ffbf41971423fa2d888ba5198be129966a69a3c4efee8514b379b2eb42522f"),
    (21, 5312, "certificate-odd-family", 5376,
     "0937860a1be123f5b4ff47524dcd303cc0aaff27f7de766a54ccb95c5bfdd981",
     "3f103930df909f41362aeb4a452a8add7adadef45164721d9b76888c33b8a89d"),
    (23, 6801, "certificate-ragged", 6840,
     "ed80afab75b6101262b3336ed1e28494fd609532070bfa7f7899d854ed5b1ab1",
     "da27cb8455ff0ab1aa4b49b4df528dea6babf02abedd5dbe5c12289910c484fd"),
    (25, 8605, "certificate-odd-family", 8649,
     "e1590068c3d50cb98bac1d27ec56b41fa28494de2039989851af5972286c828e",
     "212cf799e9d3ce580a8da38e1d7827183b45ef19a817ae5d673ba19abaa53b0d"),
)

def replay(n, m, prefix, pin):
    path = HERE / f"{prefix}-{n}-m{m}.json.gz"
    packed = path.read_bytes()
    actual = hashlib.sha256(packed).hexdigest()
    if actual != pin:
        raise ValueError(f"{path.name}: SHA mismatch")
    archive = json.loads(gzip.decompress(packed))
    if len(archive['factors']) != m:
        raise ValueError(f"{path.name}: term count mismatch")
    lines = [f"{n} {m}"]
    for triple in archive['factors']:
        if len(triple) != 3:
            raise ValueError(f"{path.name}: malformed triple")
        for leg in triple:
            if any(type(x) is not int or type(y) is not int for x, y in leg):
                raise TypeError(f"{path.name}: noninteger factor")
            lines.append(str(len(leg)) + " " + " ".join(f"{x} {y}" for x, y in leg))
    a = subprocess.run([str(HERE / 'check.run')], input="\n".join(lines)+"\n",
                       text=True, capture_output=True, check=True)
    d, count, coeffs, updates, bound, err, memory = map(int, a.stdout.split())
    observed = dict(n=d, rank=count, integer_ordered_coefficients=coeffs, nonzero_updates=updates,
                    no_wrap_bound=bound, mismatches=err, accumulator_bytes=memory)
    if (d, count, coeffs, err) != (n, m, n**6, 0) or observed != archive["exact"]:
        raise ValueError(f"{path.name}: incomplete/inconsistent exact check")
    return dict(file=path.name, sha256=actual, **observed)

if __name__ == '__main__':
    reports = [r for n,m,kind,c,p,q in PAC
               for r in (replay(n,m,kind,p),replay(n,c,"control-unpaired",q))]
    print(json.dumps(reports, indent=2))
