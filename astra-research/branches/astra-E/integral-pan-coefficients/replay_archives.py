#!/usr/bin/env python3
"""Replay the eight frozen ordered integer tapes without source catalogues or NumPy."""
import gzip
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
QG = ("q4","q4g4","q5","q8g8","q9","q10","q10g4","q12")
def cases():
    R=[]
    for qg in QG:
        p=json.loads((HERE/f"rerouted-{qg}-replay.json").read_text())
        a,b=p
        if a['n']!=b['n'] or a['rank']<=b['rank']:
            raise ValueError('bad replay receipt')
        R.append((a['n'], (a['rank'], b['rank']), (a['file'],b['file']),(a['sha'],b['sha'])))
    return R

def replay(n, m, filename, pin):
    path = HERE / filename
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
    if (d, count, coeffs, err) != (n, m, n**6, 0) or observed != archive.get("exact", archive.get("physical")):
        raise ValueError(f"{path.name}: incomplete/inconsistent exact check")
    return dict(file=path.name, sha256=actual, **observed)

if __name__ == '__main__':
    reports = [replay(n,r,f,p)for n,rs,fs,ps in cases()for r,f,p in zip(rs,fs,ps,strict=True)]
    print(json.dumps(reports,indent=2))
