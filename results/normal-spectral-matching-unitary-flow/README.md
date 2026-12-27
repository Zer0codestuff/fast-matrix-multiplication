# SP-07 | Unitary flow and a four-channel construction

27 December 2026. For complex normal matrices of the same finite order,
$d_\infty$ is the smallest possible largest eigenvalue distance over all
bijections, including multiplicities. Write $E=A-B$. Let $C_{\rm normal}$
and $C_w$ be the suprema of $d_\infty$ divided by the Euclidean operator
norm and the numerical radius of $E$, respectively, for unequal inputs.

```math
\boxed{1.03756<C_{\rm normal}\le 1.43},\qquad
\boxed{\sqrt2\le C_w\le 1.88026}.
```

The sharp constants remain open. The lower estimate for $C_w$ is the
[earlier order-two example](../normal-spectral-matching-below-one-point-four-nine/PROOF.md#6-the-parity-lattice-upper-bounds).

* [Upper bounds](FLOW.md). A radial filter applied to the full change
  of eigenbasis must be singular at a failed matching. Transporting
  the angular derivative by the unitary flow gives a constraint on its
  first Fourier modes. A piecewise quadratic potential then bounds the
  norm of every filtered unit column from below. At positive matching
  distance this gives $d_\infty<1.43\|E\|$. The
  [previous estimate](../normal-spectral-matching-paired-tails/README.md)
  $d_\infty<1.48975\|(E^*E+EE^*)/2\|^{1/2}$ can still be stronger for
  some inputs.
* [Lower bound](STRIP.md). Two extra coordinates permit a path of
  four-dimensional reflections. The construction forces a selected
  pair by one excess label in every finite section. A uniform estimate
  through the boundary transition gives finite examples above the
  [two-line ceiling](../normal-spectral-matching-paired-tails/TRANSFER.md).
  The proof works by approximation and gives no specific small order.
  A separate [three-channel certificate](../normal-spectral-matching-three-channel/README.md)
  from [@legallydav1dpro](https://x.com/legallydav1dpro) gives $1.0374128$.
* [Numerical radius](FLOW.md#4-tail-and-numerical-radius).
  [@legallydav1dpro](https://x.com/legallydav1dpro) reported the provisional
  target 1.880273. That observation prompted a finer independent replay
  of the paired-tail argument. The integer check here proves
  $d_\infty<1.88026\,w(E)$ at positive matching distance.

## Verification

Run the following command in this directory with Python 3.13,
`python-flint==0.9.0` and `shasum` available.

```sh
bash replay.sh
```

The script checks file hashes and compares three reports byte for byte.
The final dynamic program is the longest step. No optimization solver,
network access or untracked data is needed.

* [flow.py](flow.py) reads [flow.txt](flow.txt) and checks 768 polynomial
  coefficient matrices by exact rational arithmetic.
* [strip.py](strip.py) uses Arb at 100 bits for the node enclosures and
  exact integers and fractions for the interpolation and final comparison.
* [dynamic.py](dynamic.py) uses the sample enclosure from the adjacent
  [paired-tail checker](../normal-spectral-matching-paired-tails/verify.py).
  That dependency is included in the hash manifest.

These are computer-assisted proofs. The scripts check the quantitative
claims in the written arguments. The [Lean development](../../formalization/sp07/README.md)
covers the earlier 1.48999 upper bound. These new estimates have not
been formally verified in Lean or independently peer reviewed.
