# SP-07 | An independent three-channel lower bound

Contributed by [@legallydav1dpro](https://x.com/legallydav1dpro).

For complex normal matrices of the same finite order, $d_\infty$ is the
smallest possible largest eigenvalue distance over all bijections, counting
multiplicities. This certificate gives a finite pair with

```math
\boxed{\frac{d_\infty(A,B)}{\|A-B\|}>1.0374128}
```

in the Euclidean operator norm.

The construction uses three channels, a Cayley transform path and an integer
certificate on 2,048 cells. The end of [PROOF.md](PROOF.md) credits the
finite-chain approach in this repository as background. The pair is given by
formulas at order $3\times10^{190}$, which is sufficient for the argument.
No minimum order is claimed.

## Relation to the four-channel bound

The [four-channel construction](../normal-spectral-matching-unitary-flow/STRIP.md)
gives the larger value $1.03756$. We received this certificate privately on
27 December 2026, before that construction was published here the same evening.
At that point it exceeded every lower bound in this repository. The two
constructions were developed separately. This one is a second route past the
[two-line ceiling](../normal-spectral-matching-paired-tails/TRANSFER.md), and
its proof gives an explicit sufficient order.

## Verification

```sh
bash replay.sh
```

The replay needs Python 3.9 or later and `shasum`. It checks the file hashes
and compares both reports with the supplied logs. [check.py](check.py) proves
12,288 polynomial inequalities in integer arithmetic. [size.py](size.py) checks
the scalar and finite-size estimates with exact fractions. Neither program
checks the analytic steps in the written proof.

We read those steps separately, including the label counts at both ends and the
commutator estimate for the polar correction, and found no gap. We also rebuilt
finite pairs from the formulas in floating point, without using `check.py`.
With NumPy and SciPy installed, `python3 pairs.py CELLS BANDWIDTH` gives:

| Cells | Order | Fourier bandwidth | Norm | Ratio |
|---:|---:|---:|---:|---:|
| 400 | 1,200 | 20 | 2.639271 | 1.034448 |
| 800 | 2,400 | 160 | 2.632772 | 1.037002 |
| 1,400 | 4,200 | 160 | 2.632073 | 1.037277 |

The matching distance agrees with $\sqrt{1+4a^2T^2}$ to the printed precision
in each case. The limiting norm is $T\approx2.631729$. These runs use a sharp
Fourier cut-off and a denser slow profile than the proof, so they support the
construction numerically and are not part of the certificate.

This is a computer-assisted proof. It has not been formally verified or peer
reviewed.

## Files

`check.py`, `size.py`, `points.txt`, `run.log` and `size.log` are the
contributor's files, unchanged. In `PROOF.md` we removed the confidentiality
label with the contributor's permission and adapted the formula delimiters for
GitHub. We added this page, `pairs.py`, `replay.sh` and the hash manifest.
