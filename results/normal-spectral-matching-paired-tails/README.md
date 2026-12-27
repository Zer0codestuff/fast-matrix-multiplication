# Normal spectral matching with paired Fourier tails

27 December 2026. For two complex normal matrices of the same finite order,
let $d_\infty$ be their bottleneck eigenvalue matching distance, including
multiplicities. Write $E=A-B$, use the Euclidean operator norm, and put
$J(E)=\|(E^*E+EE^*)/2\|^{1/2}$ and $w(E)=\max_{\|x\|=1}|x^*Ex|$.

**Bounds.** If the matching distance is positive, then

```math
d_\infty(A,B)<\min\{1.48975\,J(E),\ 1.8803\,w(E)\}.
```

Since $J(E)\le\|E\|$, the dimension-independent constants satisfy

```math
1.03730541764380 < C_{\rm normal}\le 1.48975,\qquad
\sqrt{2}\le C_w\le 1.8803.
```

The [upper proof](UPPER.md) pairs opposite sine lobes using spherical
distance. It gives the optimal leading tail coefficient under that speed
constraint. A single diagonal correction to the constant angular mode
lets us reuse the [43,200-cell certificate](../normal-spectral-matching-below-one-point-four-nine/PROOF.md).
A separate two-term kernel improves the [numerical-radius bound](../normal-spectral-matching-tight-sandwich/PROOF.md).
The order-two example there supplies the lower bound for $C_w$.

The [lower proof](TRANSFER.md) bounds the supremum of the two-line transfer
formula between 1.03730541764380 and 1.03730541764381. A rotation argument
also bounds the separation-to-cost ratio of stationary two-state loops
that visit both poles, including independent diagonal phases of zero
total winding and unequal height splits. This ceiling applies to that
construction only. The sharp matrix constants remain open.

## Verification

Run from this directory with Python 3.13 and `python-flint==0.9.0`.

```sh
bash replay.sh
```

[verify.py](verify.py) needs only the standard library and reads the two
integer lists in the adjacent [earlier checker](../normal-spectral-matching-below-one-point-four-nine/verify.py).
[transfer.py](transfer.py) uses Arb complex ball integration for the
witness and all 63 supporting planes. The reports contain integer bounds
and comparisons, independent of the last digits returned by Arb.
The Python checks certify the numerical steps in the written arguments.
The [Lean formalization](../../formalization/sp07/README.md) covers the
earlier 1.48999 upper bound. These refinements have not been formalized
or independently peer reviewed. No priority claim is made.
