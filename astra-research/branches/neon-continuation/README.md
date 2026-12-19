# Six-level Strassen stability and the LITA diagonal test

These are independent results. The first changes an error bound, not the
product count. The second rejects a proposed reduction of the 32 by 32
product count, not every reduction.

The [adversarial error analysis](ADVERSARIAL.md) gives the exact stationary
rate and a separate lower bound for the six-level controller using one
pair of inputs across all boundary states. Its [replay](ADVERSARIAL.md#replay-and-context)
does not require LITA data.

## Replay

From this directory, with Python 3.13, NumPy 2.5.5, SciPy 1.18.1 and
SymPy 1.14.0, keep assertions on:

```sh
PY=python3
"$PY" -B period6.py
```

Only the LITA test requires external data. For an offline run, place the
two upstream files at the paths in `SHA256SUMS`. Otherwise use a fresh
checkout of the pinned [LITA source](https://github.com/khoruzhii/lita/tree/1486ce42b393f689f509ecd79717f8bc98a9d57b):

```sh
REF=../neon-lita-omega/ref/lita-repo
git clone --no-checkout https://github.com/khoruzhii/lita.git "$REF"
git -C "$REF" checkout 1486ce42b393f689f509ecd79717f8bc98a9d57b -- scripts/lita.py schemes/32x32x32_r14180.npz
shasum -a 256 -c SHA256SUMS
"$PY" -B lita_edges.py
```

`build_period6.py` is for discovery, not verification. It creates the two
compressed files exclusively, so run it in a fresh sibling copy of this
directory containing only the Python sources. Different numerical libraries
can propose different witnesses. The checker needs no optimizer.

For the separate recursive check using the earlier implementation:

```sh
"$PY" -B - <<'PY'
from period6 import P, controller
from verify_execution_exact import matmul_ref, mul_block_fsm, rand_mat
from build_certs_strassen import build_8orient_p_automaton
model = controller()
_, o, t = build_8orient_p_automaton(P)
assert t == model[1]
for s, row in enumerate(model[0]):
    for r, (_, u, v, w) in enumerate(row):
        assert (sorted(u.items()), sorted(v.items()), w) == tuple(x[r] for x in o[s])
a, b = rand_mat(64, 173), rand_mat(64, 579)
expected = matmul_ref(a, b)
for start in (0, 1):
    counts = {"mults": 0, "adds": 0}
    assert mul_block_fsm(a, b, start, 2, *model, counts) == expected
    assert counts == {"mults": 7**6, "adds": 6*(7**6-4**6)}
    print(start, counts)
PY
```

The test gave 117,649 multiplications and 681,318 additions at either start.
It checks exact products and tree counts. It does not simulate IEEE errors.

## Strassen: a two-sided certificate

Use the eight orientations and masks of the [earlier analysis](../neon-stability-theorem/THEOREM.md),
resetting signs every **six** levels instead of five. Two possible initial
parities and five internal levels with eight states give 42 labelled states.
Each state uses seven products and 18 block additions. The maximum local
input depths are 1 and 1, with balanced output depth 2. The reset does not
introduce arithmetic. No claim is made about data movement or runtime.

For this controller and separate diagonal Gram bounds per start/end state
at depth six, the infimum of the leading transfer base lies in

$$
6.44342 < B_* < 6.444402 .
$$

The earlier period-five certificate gives an upper bound of 6.550062.
The lower bound here is not a lower bound on observed error, other
controllers, longer groups, or estimates coupling distinct terminal states.

### Upper bound

For each output word and pair of boundary states, use matrices $U,V$ with
one row per active path. The entries are signed unit coefficients or zero.
The checker verifies all local Brent equations and the digit symmetry
$g\mapsto g\mathbin{\mathrm{xor}}3$ with identical transitions. A sign on a
whole path vector drops out of its outer product. This leaves 64 words out
of 4096, with four state pairs and two sides each.

`build_period6.py` iterates unit-row matrices $X,Y$ to increase the sum of
the products of the row norms of $UX,VY$. It normalizes the rows of the
two gradients and uses the path norm ratios to propose weights. A largest
eigenvalue estimate inflates candidate diagonals. None of these optimization
steps is a proof.

Let $S=2^{20}$. For the left path weight $w/S$ the checker uses
$\lceil S^2/w\rceil/S$ on the right. This dominates the exact reciprocal,
including for the absolute Gram row sums. For each side the stored diagonal
and reconstructed Gram have integer numerators $D,H$ over $S$. Given an
untrusted integer factor $Q$ proposed by rounding a Cholesky factor, verify
that $S(D-H)-QQ^T$ has positive diagonal strictly greater than each row's
absolute off-diagonal sum. Thus $D-H$ is positive definite on the active
support. Zero coordinates outside that support are harmless. Integer range
checks precede the dense products and row sums. All 512 inequalities pass.

Form the two-by-two trace matrices $M_X(a)$ from these diagonals, for side
$X$ and reduced word $a$. The separate column caps give $B<6.446790$.
For the sharper bound, take the maximum ratio over every $a,b,t$:

$$
\Lambda_X=\max_{a,b,t}
\frac{(\mathbf1^T M_X(a)M_X(b))_t}{(\mathbf1^T M_X(b))_t}.
$$

Since the matrices are nonnegative, peeling the leftmost word repeatedly
gives the required all-length bound with
$C_X=\max_b\mathbf1^T M_X(b)\mathbf1/\Lambda_X$ for positive lengths.
The exact rates are

```
U  2774864121837290289753 / 38737600366247936
V  1849936918564486604693 / 25827057175887872
```

For $L=6m$ levels, set $B=(\Lambda_U\Lambda_V)^{1/12}$,
$f=1+\varepsilon$ and $K=3596733/10^6$. The maximum absolute-row-sum to
diagonal ratio is $148138784/11451241<K^2$. Under the relative-error model
of Theorem 1, the maximum-entry error is bounded by

$$
\sqrt{C_UC_V}\, B^L
\left[f^{1+2L}(1+K(f^6-1))^{2m}-1\right]
\lVert A\rVert_{\max}\lVert B_{\rm in}\rVert_{\max}.
$$

The checker compares twelfth powers over the rationals. The leading base
is below 6.444402. Including higher orders at $\varepsilon=2^{-11}$ gives
$B f^2(1+K(f^6-1))^{1/3}<6.473303$. This assumes exact stored inputs, scalar
leaves, balanced output sums and no overflow or underflow. A partial group
of at most five levels can be bounded separately with a constant prefactor.
These are worst-case bounds, not accuracy ratios or a rank improvement.

### Lower bound without fixing a transfer norm

Repeat the output word `001111`. For each start/end pair let $X,Y$ be
the stored integer witnesses divided by $2^{24}$, with every row of norm
at most one. Define $L_{st}$ by summing the products of the row norms of
$UX,VY$, rounding each product down on the $2^{-48}$ grid. The checker
uses integer square roots. For any positive reciprocal path weights and
diagonal majorizers, pairing the Gram inequalities with $XX^T,YY^T$ and
applying Cauchy-Schwarz gives

$$
L_{st} \le \sqrt{M_U(s,t) M_V(s,t)} .
$$

Multiply the entrywise bounds along each state path, sum paths and use
Cauchy-Schwarz again. For either start $s$ and any number $m$ of repeated
words,

$$
e_s^T L^m\mathbf1 \le
\sqrt{(e_s^T M_U^m\mathbf1)(e_s^T M_V^m\mathbf1)} .
$$

Thus every admissible trace-growth bound has base at least $\rho(L)^{1/6}$.
The positive two-by-two matrix has a negative characteristic polynomial at
$6.44342^6$, proving the strict lower endpoint. This argument does not
assume a one-word column cap or a particular suffix length.

## LITA: why the proposed 90-product saving fails

The [reference construction](https://github.com/khoruzhii/lita/blob/1486ce42b393f689f509ecd79717f8bc98a9d57b/scripts/lita.py)
regenerates all 12 coefficient arrays of the 14,180-product catalog entry.
The previous pair tests required literal equality before pooling. Even at
the reference diagonal, the difference has 24 monomials. Writing
$P_{ij}=Y_0(i,j)+Y_2(i,j)$ and $S_{ij}=Y_2(i,j)+Y_3(i,j)$, the oriented
contribution is

$$
\operatorname{cyc}(-g,P_{ij},u_j)+\operatorname{cyc}(g,u_i,S_{ij}).
$$

Add both orientations. When summed over ordinary vertices, the weighted
column and row closures send these expressions to the boundary, since
$P_{ii}=S_{ii}=0$, $\sum_{i\ne j}P_{ij}=14P_{s j}$ and
$\sum_{j\ne i}S_{ij}=14S_{i s}$ for the closing vertex $s=16$.
`lita_edges.py` verifies the symbolic identity and the physical closures.

Keep the edge-coordinate parts of the 24 factors on each leg fixed.
Allow an independent shift on every factor by a new diagonal variable,
even without cyclic symmetry, and allow arbitrary pooling for terms with
fewer than two edge coordinates. On the other two legs there are eight
edge variables each. The resulting 64-by-24 matrix of dyads has rational
rank 24. Appending the eight diagonal-direction columns raises it to 27.
The five-dimensional compatible subspace consists exactly of independent
changes of slots 1 and 2 at either vertex plus a common change of slots
0 and 3 at both vertices. The same test applies to each leg by rotation.

In particular the proposed distinct $g_i,g_j$ fail this necessary local
condition. Only the common change affects the two copies of each pivot
$\pi$. In the reference column adjustment with $Y_0(i,i)=Y_3(i,i)=g$,
substitution gives

$$
\pi_{ij}=X_0(i,i)+X_1(i,j)+X_2(j,i)+X_3(j,j)-3g.
$$

The 240 four-entry forms are distinct, so a shared $g$ can cancel only
one directed pivot per leg. This does not rule out changing the dyads
themselves, coupling packets or using other cancellations.

For a concrete negative control, split the 16 ordinary vertices into
cycles of lengths 3 and 13. Choose $g_i$ so that the average-shift pivot
vanishes on each cycle edge. Use the mean at the closing vertex and in
the reference boundary/center formulas. This produces 14,090 nonzero
terms but fails even on $A=B=E_{00}$: entry $(0,0)$ is
$-56501/37632$ instead of 1. This particular completion is not a matrix
multiplication algorithm. The replay checks a counterexample, not a full
Brent sweep for the catalog.
