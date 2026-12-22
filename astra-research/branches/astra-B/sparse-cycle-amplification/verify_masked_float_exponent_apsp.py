#!/usr/bin/env python3
"""Exact finite checks of affine edges and compact-exponent min-plus decoding."""
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
from random import Random


def fmul(x, y, d, mod):
    out = 0
    while y:
        if y & 1:
            out ^= x
        y >>= 1
        x <<= 1
        if x >> d:
            x ^= mod
    return out


def pow2(e):
    return Fraction(1 << e, 1) if e >= 0 else Fraction(1, 1 << -e)


def log_floor(x):
    assert x > 0
    e = x.numerator.bit_length() - x.denominator.bit_length()
    return e if x >= pow2(e) else e - 1


def rn(x, p):
    if not x:
        return x
    g = pow2(log_floor(x) - (p - 1))
    v = x / g
    q, r = divmod(v.numerator, v.denominator)
    if 2*r > v.denominator or (2*r == v.denominator and q & 1):
        q += 1
    return q * g


def fixture(d, mod, w):
    Q = 1 << d
    root = 1 << (d//2)
    n = Q * root
    mask = root - 1
    M = 112
    g = (w-1).bit_length() + 4
    rng = Random(54132+d+w)
    A = [[None if rng.randrange(3)==0 else rng.randint(-M,M) for _ in range(w)] for _ in range(n)]
    B = [[None if rng.randrange(3)==0 else rng.randint(-M,M) for _ in range(w)] for _ in range(n)]
    A[:5] = [[None]*w, [-M]*w, [M]*w, [0]*w, [0]+[None]*(w-1)]
    B[:5] = [[None]*w, [-M]*w, [M]*w, [0]*w, [1]+[None]*(w-1)]
    phys_A = [[pow2(-g*(a+M+1)+2) if a is not None else Fraction(0)
               for a in A[a0*root+(b&mask)]] for a0 in range(Q) for b in range(Q)]
    phys_B = [[pow2(-g*(a+M)) if a is not None else Fraction(0)
               for a in B[x0*root+(y>> (d//2))]] for x0 in range(Q) for y in range(Q)]
    seen = set()
    zeros = all_ties = mixed_min = 0
    flip_projection = insufficient_gap = truncated_negative = 0
    outputs = 0
    digest = sha256()
    for a0 in range(Q):
        for x0 in range(Q):
            product = fmul(a0,x0,d,mod)
            for b in range(Q):
                y = product ^ b
                i,j = a0*root + (b&mask), x0*root + (y>>(d//2))
                assert (i,j) not in seen
                seen.add((i,j))
                b0 = (i&mask) ^ (((j&mask) ^ (product>>(d//2)))<<(d//2))
                assert b0 == b and product ^ b0 == y
                yy = phys_B[x0*Q+y]
                exact = sum((x*t for x,t in zip(phys_A[a0*Q+b], yy) if x and t), Fraction(0))
                terms = [v+t for v,t in zip(A[i], B[j]) if v is not None and t is not None]
                expected = min(terms) if terms else None
                if exact:
                    shifted_exponent = -g*(expected+2*M+1)
                    assert pow2(shifted_exponent+1) <= exact/2
                    assert 2*exact < pow2(shifted_exponent+g)
                    for z in [exact/2, 2*exact] + [rn(exact,p) for p in (1,2,4,9,16,24)]:
                        e = log_floor(z)
                        assert -(e//g)-(2*M+1) == expected
                        trunc = -(abs(e)//g) if e < 0 else e//g
                        truncated_negative += -trunc-(2*M+1) != expected
                        outputs += 1
                    # Mutant: encode with g=1 but use the same robust decoding rule.
                    bad = sum((pow2(-a-2*M+1) for a in terms), Fraction(0))
                    insufficient_gap += -(log_floor(2*bad))-(2*M+1) != expected
                    all_ties += len(terms) == w and all(x == terms[0] for x in terms)
                    mixed_min += len(set(terms))>1 and terms.count(expected)>1
                else:
                    assert expected is None
                    assert all(rn(exact,p)==0 for p in (1,2,4,9,16,24))
                    zeros += 1
                wrong_j = x0*root+(y&mask)
                wt = [v+t for v,t in zip(A[i],B[wrong_j]) if v is not None and t is not None]
                flip_projection += (min(wt) if wt else None)!=expected
                digest.update(f"{i},{j}:{expected};".encode())
    assert len(seen)==n*n==Q**3
    assert min(zeros, all_ties, mixed_min, flip_projection, insufficient_gap, truncated_negative)>0
    return dict(Q=Q, n=n, w=w, edges=len(seen), interval_and_rne_checks=outputs,
                zero_outputs=zeros, all_w_terms_tied=all_ties, mixed_min_ties=mixed_min,
                wrong_axis_mutants=flip_projection, small_gap_mutants=insufficient_gap,
                truncation_toward_zero_mutants=truncated_negative, logical_output_sha256=digest.hexdigest())


if __name__ == "__main__":
    result = [fixture(4,0x13,3), fixture(4,0x13,9), fixture(6,0x43,5)]
    out = json.dumps(result, indent=2, sort_keys=True)+"\n"
    Path("MASKED-FLOAT-EXPONENT-APSP-REPLAY.json").write_text(out)
    print(out, end="")
