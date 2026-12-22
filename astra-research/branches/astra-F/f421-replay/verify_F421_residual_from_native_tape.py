"""Independent, unbounded integer / exact fraction source verification."""
from pathlib import Path
from itertools import product
from math import prod
from fractions import Fraction
from hashlib import sha256
import json

root = Path(__file__).resolve().parent
src = root.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
pin = '312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
assert sha256(src.read_bytes()).hexdigest() == pin
D = json.loads(src.read_text())['slot_factors']
assert len(D) == 48

def eval_factor(pair):
    e, c = pair
    assert len(e) == 6 and all(type(q) is int and q >= 0 for q in e)
    base = (-1, -2, -1, -2, -1, -2)
    num = sum(v*(-1)**sum(power) for power,v in c)
    den = prod(q**n for q,n in zip(base,e))
    return Fraction(num,den)

def eval_atoms(atoms):
    return [tuple(tuple(eval_factor(p) for p in leg) for leg in slot) for slot in atoms]

def from_atoms(atoms):
    return {k:sum(prod(f[j][k[j]] for j in range(3)) for f in atoms)
            for k in product(range(16), repeat=3)}

R = from_atoms(eval_atoms(D[32:]))
assert len(R) == 16**3 and all(c.denominator == 1 for c in R.values())
U = [[1,2,3,4,5,6,9,12],[0,1,2,3,4,6,8,9],[0,1,2,3,4,5,6,7]]
Y = [[sum((R[i,j,k].numerator%2)<<l for l,k in enumerate(U[2])) for j in U[1]] for i in U[0]]

def rank(rows):
    P = {}
    for q in rows:
        while q:
            h=q.bit_length()-1
            if h in P: q ^= P[h]
            else: P[h] = q; break
    return len(P)

Z = {(i,j,k):(Y[i][j]>>k)&1 for i,j,k in product(range(8),repeat=3)}
ranks = [rank([sum(Z[p]<<slice_index for slice_index in range(8)
                   for p in [tuple(slice_index if j==a else fixed[(j-a-1)%3] for j in range(3))])
               for fixed in product(range(8),repeat=2)]) for a in range(3)]
assert ranks == [8,8,8]
C = json.loads((root/'residual16_binary_exact_projection.json').read_text())
assert C['source_sha'] == pin and C['physical_coordinate_slices'] == U
assert C['projected_tensor_row_bits'] == Y
assert [[int(c) for c in s.split()] for s in (root/'residual16_binary_exact_projection.txt').read_text().splitlines()] == Y
d961 = root.parent.parent/'astra-D'/'verify-D961-DPS48-universal-binary-residual.json'
raw = d961.read_bytes()
assert sha256(raw).hexdigest() == '4d31b2a0f0684b9073c9e9cf9a3cfe0b9e5f4fc3808ef7c49669637f755e399d'
D = json.loads(raw)
assert D['binary_concise_axes'] == U
S = set(map(tuple,D['binary_concise_support']))
assert S == {p for p,v in Z.items() if v}
print(f'Exact equality to D961 concise binary tensor: {len(S)} nonzero coordinates.')
print(f'4096 rational coefficients, all integral; {sum(bool(v)for v in R.values())} nonzero; binary projection marginal ranks {ranks}.')
