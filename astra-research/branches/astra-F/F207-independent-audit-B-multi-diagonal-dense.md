# F207 — Independent audit of B's multi-diagonal tape and dense transfer

Reviewed only the ordered tape, the identity/routing of its correction products, and the associated finite physical coverage/counts, with an independent implementation. Pass; no hidden mixed term or hidden repeat within one output. This is not a novelty, runtime, general exponent or arbitrary-inner-width claim.

For an output i, put S_a=Σ_{j≠i}a_j and S_u=Σ_{j≠i}u_j. Expansion in the free ordered symbols gives

    (S_a+a_i)(S_u+u_i) − (S_a+b_i)(S_u−v_i)
      = a_i u_i + b_i v_i + (a_i−b_i) S_u + S_a(u_i+v_i).

The S_a S_u term cancels, including all interactions among two indices that are both different from i. The other two terms are exactly the row and column banks. In the first the left row stays i; in the second the right point stays i. A fixed ordered physical pair (r,c) therefore always determines exactly the same two polynomials and the same sign, regardless of j, matching, direction, β or offset. No swapping product arguments or identifying a geometric label with a data coordinate is needed. A label pair used as a desired dense output in another matching is not a dependency between outputs: the reuse bank takes inputs directly, not output contractions.

In a fixed output and its unique matching, H0 can occur only per distinct other column and H1 only per distinct other row. A pair could occur in both roles for that one output only if it were the anchor's own row and column, which is not a cross pair. Thus one may reuse values across the entire dense problem without increasing the magnitude of an output coefficient or omitting a correction application. The same proof handles rings of characteristic two; it does not use a cancellation rule requiring 2 invertible in the data ring.

Independent cross-check, `python3 audit-B-shared-path/replay_multi_diagonal_ordered.py`:

* Symbolic free ordered A×B monomials on k=1,2,3,9,27; exact signs and no residual unwanted terms.
* Separate GF(9) polynomial-basis fixture, constructing a minimum-size label set by scanning all 512 subsets. At offset zero, 729 physical outputs each once; in all nine translated masks, 6,561 distinct dense outputs. Exact coefficient comparisons and noncommuting M₂(Z) blocks pass; reversing multiplication in both banks fails at all 6,561 dense outputs for this fixture.
* Dense translated fixture had 26,244 applications but just 8,748 physical bank keys, each used three times. Its 4,374 distinct cross coordinates also occur as outputs, all without a dependency or repeat. For the zero mask, no cross coordinate is an output. The cross offset relative to its own mask was checked at every use: −λ²/2=1 in this fixture.
* Independent grid geometry of densely translated k=3, F₂₇² labels checks all 531,441 output positions via the difference/coset partition, all off-diagonal difference types, and the bound 708,588+77,274=785,862. The 77,274 is a two-per-pair pool upper bound, not a measured minimum. The unbounded-k family follows the note's algebra; this finite replay is not a new asymptotic or literature audit.

Only harmless notation caution: trilinear/output factor coefficients are reused per output according to the ordered role, whereas physical gate values are banked globally; occurrences and products are different counts. In the dense proof with translations one must budget both H types for a recurring pair even if it is an output elsewhere; the note already does so.
