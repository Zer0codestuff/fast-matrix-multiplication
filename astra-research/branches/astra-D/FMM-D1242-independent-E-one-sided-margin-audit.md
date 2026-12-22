# D1242 — independent audit of one-sided Pan margin chart and signs

Audited §§1–2 of E `ONE-SIDED-MARGIN.md`, pin 8adf672c…. **Pass.**
I did not re-run the large coefficient replay or audit the comparison §4.

1. For the extended chart the two old paired blocks under PWE
   stay identity: the −m_i row pairs only with u_i and the u_i
   row pairs only with v_i. The new p₀ row pairs only with
   z=p₀+m₀ at weight +1. Left marginals vanish, and right
   marginals are exactly the indicator of all u_i and z.
   This licenses unequal per-axis fine widths with no hidden
   division; ordered identities are read over Z first.
2. In an independent full ordered arc expansion, divide the
   symmetric-orbit multiplicities by three and group by the
   unique endpoint. A singleton arc following the repeated arc
   has the distinct endpoint at the sink; the other case
   vanishes by the left marginal. The 24 nonzero right-margin
   fine monomials have exactly the *opposite* signs of the
   twelve stated counterterms after opening each D into its
   two entries. This matches the explicit compensation (the
   table is a counterterm table, not a raw contribution table).
   One-arc terms still have a missing total S=0, and the
   ordinary three-arc sector is untouched. Independent receipt
   `0adf9fa5f460c9fea6b3c541fbc001840e7cb36f07c029c819c92b63e2ae03d8`.
3. Repeated correction is additive: each two-D/one-S term
   makes the weighted S sum −2w_i D_i+Y_i, giving exactly one
   +Y_i atom per leg in addition to the prior +2w_i diagonal.
   The ±9 all-equal compensation and cubic-to-two substitutions
   are algebraic expansions, distinct from the subsequent
   layer count. Checking same-sign coalescences by actual
   signed support in each chart is necessary and sufficient.
4. Under one active physical axis, for the m₀→p₀ cycle the
   r→m₀ factor vanishes in every mode/fine pair. The sole
   possible p₀→r variation is the outgoing leg from the
   augmented axis. In the mixed sum, its full weighted marginal
   on the following unaugmented axis is zero and every
   constant term vanishes by S=0. In symmetric distinct
   cycles, omit only the two anchors from the full sum; the
   m₀ contribution is zero, leaving −X(p₀,p₀) in the sole
   varying leg. Multiplication by the fixed w_m₀ w_p₀=−1
   makes the replacement positive. A three-cycle cannot
   repeat the directed m₀→p₀ edge, even if the remaining
   label equals one of the endpoints, so no over-deletion.
