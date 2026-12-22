# D847 — DPS48 is gauge-optimal; the matched variance ranking reverses after blocking

Use D846's exact-linear stochastic Frobenius mean-square criterion, minimizing over all **oblivious physical orthogonal orientation schedules** and taking the worst fixed input. First allow any fixed real physical gauge (G_0,G_1,G_2\) on the published DPS48 factor list (including nonorthogonal gauges), and then apply that criterion. On the full physical gauge orbit, the public tape minimizes it at **7/3** per fourfold macro level. The conclusion extends to each Kronecker power of that tape under the *entire* (GL_{4^L}(\mathbb R)^3\) physical gauge group, including arbitrary mixing of recursion digits. This is not a statement among other rank-48 or larger tape decompositions.

The matched comparison with balanced Strassen\(^{\otimes 2L}\), separately optimized on its entire physical gauge orbit, is:

| Full macro size | DPS48 power optimal variance factor | Nested Strassen power optimal variance factor | Lower variance rate |
|---|---:|---:|---|
| 4 | 7/3 | 2339/972 | DPS48 |
| 16 | 41/9 | 4310921/944784 | DPS48 |
| 64 | 283/33 | 9103967969/1122403392 | nested Strassen |

In fact DPS48 wins for L=1 and 2, and nested Strassen wins for **every** L≥3. Thus a matched optimum at one blocking depth cannot determine the comparison after arbitrary entangling physical gauge reoptimization of larger blocked kernels. At the same macro dimension these are normalized **Frobenius variance** rates, not RMS rate per level without the square root, per-entry stability, operation totals or timing; the product counts in the compared tapes are (48^L\) vs (49^L\). The stochastic model and exact-linear assumption are D846's.

## Exact balance of the fixed public DPS tape

Use D846 invariants \(\Phi=\sum \|A_i\|_F²\|B_i\|_F²\|C_i\|_F²\) and \(\Psi=\sum \|A_iB_i\|_F²\|C_i\|_F²\), cyclic physical order. The coefficient arithmetic is rational. The first summed outgoing and incoming moment at **each** physical axis for Φ is exactly (128 I_4\), where an individual numerator (AA^T\) is weighted by the two other squared factor norms, and each incoming moment uses the corresponding transposed product. For Ψ, treat \((A_i B_i,C_i)\) as the two opposite physical factors; both incoming/outgoing moments at each remaining outer axis are exactly (48 I_4\). The middle gauge cancels in Ψ. Thus both functions are stationary on every symmetric polar direction. Both are positive sums of products of Frobenius norm squares on exponential polar paths, hence convex on each path (in eigenbases each squared factor norm is a positive sum of exponentials). Stationarity gives simultaneous global minima \(\Phi=512,\Psi=192\), not agreement only for a common 4×4 gauge.

For the L-th Kronecker power the weighted moment for Φ is the tensor power of its base summed moment: factor norms, within-atom weights and the weighted left/right matrix factorizations all factor by digit. The same applies to Ψ since multiplication of the paired factors commutes with the Kronecker product. These are equalities of full \(4^L\times4^L\) physical matrices, so stationary along arbitrary symmetric directions, not only Kronecker-gauge tangents. The same polar proof gives the exact minima \(512^L,192^L\).

Equality of Φ forces the relative physical gauges to be scalar orthogonal. Indeed equality in a convex polar path forces each positive log-convex atom contribution constant; the logarithm of each factor norm is then affine. In each physical axis the base rank-one outgoing rays number eight projectively, span all four coordinates and form a connected graph under nonzero inner product (checked exactly). Their tensor products arise from rank-one factors of a whole-mode product, span, and remain connected because one can change one factor along a graph edge at a time. Affine log norm of the outgoing rank-one vector on a symmetric polar path requires that ray to lie in one eigenspace; connectivity and spanning force the polar generator to be scalar. This justifies the equality statement without assuming rank-two factors are partial isometries. As both coefficients at the aligned Haar endpoint are positive, any minimum of the combined rate must minimize Φ as well.

## Converting the invariants to a matched comparison

At square physical size d the aligned endpoint τ=1 in D846 simplifies to

    f_Haar(τ=1) = (Φ+2Ψ)/(d³(d+2)).

It is a lower bound at every gauge, since τ=1 is an allowed pure input pair. At the two displayed balanced witnesses it is also the worst endpoint because \(\Psi>\Phi/d\) (for all the indicated powers). The minima therefore give the exact optimal rate, not just a lower bound. For Strassen's two-digit power the base invariants at dimension four are \(\Phi_S=40000/81,\Psi_S=1936/9\); the global entangling-gauge optimization is proved in D846. At dimension \(d=4^L\), compare just the numerators:

    DPS: 512^L + 2·192^L,
    nested Strassen: (40000/81)^L + 2·(1936/9)^L.

Put \(P_L=512^L-(40000/81)^L>0\), \(Q_L=(1936/9)^L-192^L>0\). DPS is better iff \(P_L<2Q_L\). The exact first three cases give the table. The ratio P_L/Q_L increases strictly: for x>y>0 the growth ratio of \(x^L-y^L\) is >x and no greater than x+y for L≥1. Here \(512>1936/9+192\), so the ratio cannot recross after L=3. This comparison does not imply one scheme runs faster, and entangled non-gauge shape changes in either family remain outside the certificate.

`verify_D847_dps_entangling_minimax.py` and its result JSON reproduce both complete signed moment identities, the rank-one ray connectivity tests, and exact rational comparison points. The weight balance/convexity method is standard; the second invariant and the matched orbit optimizer/reversal apply specifically to D846's stochastic variance model. The real physical gauge ranks are unchanged.
