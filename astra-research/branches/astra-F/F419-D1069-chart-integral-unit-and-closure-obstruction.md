# F419 — Complete scalar integrality obstruction for the labelled D1069 chart and its ordered-atom closure

For the fixed D1069 three-independent-vertex 4×4 rank48 scalar family (SHA 312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7), let R be any commutative domain with fraction field K. On the defined scalar chart, integrality of all atoms after **any** physical GL4(K)^3 isotopy and arbitrary per-term scalar redistribution is possible **if and only if**
\[
            t_0,\ t_0-1,\ t_1,\ t_2,\ t_2-1\text{ are units of }R.
\]
Only t₁ need be a unit at the middle vertex: t₁=1 is regular. In particular no point of this complete rational chart gives an integer rank48 tape over Z or a local integral one over Z₂. The same conclusion holds on its Zariski closure of **ordered regular atoms**, not just the interior rational chart. This is a chart-wide obstruction, not global nonexistence of integral rank48, nor an obstruction to noncentral companion transport on larger formats such as 8×12×12.

## 1. Balanced mixed traces are polynomial in atom entries

Write the three cyclic matrices of atom i as \(A_i,B_i,C_i\). A physical vertex change sends them respectively to \(G_0A_iG_1^{-1},G_1B_iG_2^{-1},G_2C_iG_0^{-1}\), so every mixed trace \(\tau_{i,j,k}=\operatorname{tr}(A_iB_jC_k)\) is invariant before term-factor scalings. For a list of triples with each term label having the same multiplicity as first, second, and third entry, the product of those traces is unchanged by arbitrary scalings \(A_i\to a_i A_i,\ B_i\to b_i B_i,\ C_i\to c_i C_i\) with \(a_i b_i c_i=1\). More: after expanding the traces, regroup the scalar components by term label. Every monomial is a product of **entries of the actual rank-one atom tensors** \(A_i\otimes B_i\otimes C_i\), one entry for each common multiplicity of that label. Thus even integrality of the atoms without prescribed integral individual factors implies integrality of every such invariant. This also makes their values well-defined before choosing factorizations on a closure, including a zero atom.

Ten exact invariants are certified in f419-replay/verified_scalar_integrality_obstruction.json: \(\pm t_j,\pm 1/t_j\) for each j, and \(-(t_j-1),1/(t_j-1)\) for j=0,2. A small subset of the explicit zero-based three-trace motifs is:
\[
\begin{array}{c|l}
t_0&(4,4,12),(12,26,26),(26,12,4)\\
1/t_0&(3,3,22),(22,29,29),(29,22,3)\\
1/(t_0-1)&(0,0,27),(27,44,44),(44,27,0)\\
t_1&(2,22,2),(22,37,37),(37,2,22)\\
1/t_1&(0,28,0),(28,36,36),(36,0,28)\\
t_2&(1,1,21),(21,27,1),(27,21,27)\\
1/t_2&(0,0,17),(17,30,0),(30,17,30)\\
1/(t_2-1)&(0,0,14),(14,41,0),(41,14,41).
\end{array}
\]
Since R is a ring, integrality of t_j also gives integrality of t_j−1. This proves necessity. Conversely D1069 places all coefficients in \(R\) as soon as these five quantities are units: its displayed denominator inventory has no \(t_1-1\) factor. No gauge is needed for sufficiency.

## 2. Closure obstruction and precise scope

Call the polynomial invariants for \(t_0,1/t_0,1/(t_0-1)\) respectively f,g,h. On the ordered atom chart **and every physical isotope** the polynomial equations \(fg=1\) and \((f-1)h=1\) hold. They persist on its Zariski closure in the affine space of all ordered atoms. At any integral point of that closure, f and f−1 would both be units. In Z₂ their residues cannot both be nonzero in F2, and the same obstruction in Z follows, independently of any bounded parameter, lattice depth, additional singular specialization, or atomic factors. Likewise t₂ follows from its own three invariants. Since the identities are polynomial with integer coefficients, in a meromorphic chart arc every atom may have a regular limit only if these quantities remain units in the arc parameter; finite regular-atom degeneration cannot sneak through an exceptional parameter pole. If term labels are permuted allow the finite union of these closures, each with relabelled motif tests. This reasoning does **not** exclude nonregular per-atom poles cancelling in the **total** tensor and then admitting some unrelated integral exact tape, or integral rank48 in a genuinely different family. The unit-valued polynomials also recover all three parameters on the interior labelled chart, so they are not merely vertex-basis gauges.

Related known technique: balanced trace invariants for tensor decompositions and the earlier local one-parameter audit D876 have the same invariance principle; the new fact is the explicit multivertex unit recovery and closure obstruction for this particular independent chart. This does not undermine the all-ring companion substitution: a matrix T and T−I can both be unimodular even when no scalar and its translate are units.

## 3. Replay and bounded scouts

Run python3 f419-replay/verify_labelled_chart_unit_obstruction.py. It independently evaluates the ten identities by integer mixed-radix encoding and per-coordinate degrees/l1 bounds after clearing denominators; it does not rely on the discovery filter, which used 622,656 balanced three-trace motifs and sample finite-field fingerprints followed by exact sparse rational normalization. The failed scalar/radius-one lattice scouts and contiguous/exceptional coordinate-profile scouts are in the same folder and are not the proof. Raw scalar searches were not used to exclude any part of the continuous chart. No publication.

