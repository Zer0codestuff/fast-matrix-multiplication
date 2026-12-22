# D835/D838 — Strictly distinct fixed-entry and whole-output moment thresholds

The setting is D833: the public rank-48 DPS program, independently sampled node-wise exact RandABC orientations, exact linear maps, scalar leaf SR and ideal normal range. The fixed-entry one-step power coefficient π_p differs from D833's whole-output κ_p: the sum in π_p is over child terms only, retaining the local image of one fixed original output coordinate in the weight (W_t[x]) and its joint correlation with the two transported input forms. Maximize over the two local trace-one input Grams as in D833; their maxima occur at rank one by separate convexity. Symmetry gives the same function for any fixed marked original coordinate.

The D833 phase proof carries over to a single marked scalar output at every depth. Its conditional variance decays with exact-linear factor 1/2 by D825 (instead of the variance-profile (\sqrt{197/288}\)); the mixed-moment recurrence no longer needs spatial Hölder because a single output coordinate is used. On Kronecker inputs the matching lower proof uses the same fixed marked coordinate recursively, with the appropriate local output weight at each node, so its orientation average is π_p^k. Thus a uniform pth moment for a single chosen output entry holds iff π_p≤1 under independent actual adjacent-leaf SR; the upper implication also allows dependent arithmetic under the conditional model. The same two-step inequalities apply as in D833; the boundary equality is included using geometric decay of variance, not inferred from a constant leading asymptotic.

The entry threshold (p_*^{\mathrm{entry}}) with π_p*=1 obeys

    289/48 < p_*^entry < 495/64,
    whereas 35/8 < p_*^global < 477/80.

**In particular, at p=6 one entry at a time has a size-uniform (indeed decaying) moment bound, but the sum over all output entries does not.** This is a distinction within the same algorithm with the same error model, not an artifact of comparing two implementations. It does *not* on its own establish a sixth moment bound on the random maximum entry.

## Marked quartic and upper crossing fixture (D835)

Rebalance the marked-position D827 Gram by the elementary monomial operation also used in D829: if on either leg an ordered product of distinct pure squares appears, move that leg to the equal mixed quadratic pair, retaining the exact same monomial and its normalization multiplicities. This gives an exact cap π_4≤3/16 across 392 parity blocks, tighter than the raw marked Gram cap. The exact D832 histogram certifies π_(495/64)>1 using an integer lower root enclosure of each absolute multiplier power. `verify_D835_marked_fourth_sos.py` reproduces both checks. The stronger lower crossing endpoint below replaces the weaker `179/32` derived from π₄ and the absolute atom maximum alone.

## Unconditional marked sixth-power bound (D838)

Fix rank-one input Grams (unit vectors a,b of local coefficients) and let m be the squared energy of a in the **original marked row**, n that of b in the **original marked column**. Choose arbitrary positive q_A,q_B. After any orientation, the marked row and column move jointly to the local output coordinates x=(p,q). Cauchy–Schwarz on the marked/off-marked pieces gives

    |U_t(a)|² ≤ (1−m+q_A m) (‖U_{t,off row p}‖² + ‖U_{t,row p}‖²/q_A),
    |V_t(b)|² ≤ (1−n+q_B n) (‖V_{t,off col q}‖² + ‖V_{t,col q}‖²/q_B).

This absorbs two of the six input factors on each side. The remaining quartic expectation is as in D827 with four kinds of nonnegative weights

    W_t[x]^6 · ‖U_{t,side α}‖² · ‖V_{t,side β}‖²,  α,β∈{0,1}, 1=marked.

Preserve the conditional dependence on the local marked p,q during the full twirl. Compute those four exact weighted quartic Grams and rebalance paired pure squares without changing their polynomial coefficients. Split the normalized joint quadratic lift into nine sectors ((r,s)\in\{0,1,2\}^2) by the number of marked A-row and B-column indices on the basis pair. The sector vector of its subvector norms is

    y = (1−m, sqrt(2m(1−m)), m) ⊗ (1−n, sqrt(2n(1−n)), n).

If a sector pair has different marked-sign parity on either leg, its weighted Gram block vanishes exactly. For each of the four weight choices, bound the top eigenvalue of each diagonal sector block and the singular norm of each off-diagonal sector block across all parity blocks. Those verified rational ceilings assemble a 9×9 matrix (C_{\alpha\beta}), ensuring the weighted quartic expectation is at most (H_{\alpha\beta}=y^T C_{\alpha\beta}y). Positivity is certified by an exact fixed-point residual; singular-value cases use the usual symmetric two-off-diagonal-block lift. The parity condition implies all nonzero terms of H use either two copies of the square-root middle norm (which squares away) or none. Thus each H is an ordinary polynomial of separate degrees ≤2 in (m,n), not an interval estimate involving square roots.

Combining the inequalities gives for any positive (q_A,q_B) the polynomial upper bound

    (1−m+q_A m)(1−n+q_B n) Σ_{α,β} H_{αβ}(m,n)/(q_A^α q_B^β).

The weights may be chosen as a function of m,n *in the proof only*; no change to computation, randomization or cost is required. A finite list from `{1/2,3/4,1}²`, rational bivariate Bernstein coefficients and 22 dyadic leaf squares covering [0,1]² prove that at least one such upper bound is ≤39/40 at every pair. The proof uses a certified Bernstein coefficient maximum on every leaf; the numeric scout grid is not a trusted step. Four groups each of 656 exact spectral tests, and exact dyadic coverage at depth 7, pass in `verify_D838_marked_sixth_continuum.py`.

Hence π₆≤39/40<1. With the exact largest local multiplier at most 2√2, π_(289/48)≤(39/40)(2√2)^(1/48)<1. Both inequalities are strict. In contrast D833's exact whole-output histogram yields κ₆≥269163/262144>1. The entry and global critical exponents are therefore strictly separated. The exact-linear conditioned variance factor gives geometric entrywise decay at order six via the D833 recurrence (any base strictly greater than max(π₆, (1/2)^3) for the normalized **sixth moment**). This is an upper rate, not a practical error measurement or a rank improvement.
