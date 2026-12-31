# Independent review and formal verification

**Importance: 9.5/10 (pure extremal combinatorics).** This is a polynomial-order counterexample to the weakened local-density conjecture for ordinary hypergraph saturation, for every uniformity r >= 3. It does not settle the exact saturation exponent or the integer-exponent conjecture. No computing performance or hardware improvement is claimed.

The preserved proof gives an explicit nine-vertex, eighteen-edge 3-uniform example of local density 1 and saturation number at least a constant times (n^{11/10}). The same construction gives, for every r >= 3 and n >= r,

```
sat(n,F_r) >= n^(1+1/(r*(r+1)-2))/(1000*r^6).
```

## Verification

The independent review checked the full argument in Sections 2–4. A saturation witness on a shadow-independent tuple must use its single special edge. Every ordinary witness vertex then has two distinct old shadow adjacencies to the tuple. The high-degree core contains all ordinary witness vertices when the tuple also avoids low-degree common neighbors. A core bank of sizes 2,...,r has at most (r) distinct outside support vertices: (r+1) such supports would give an actual complete (r)-partite host containing the forbidden pattern. The union of supports is therefore bounded by (r|C|^L), where (L=r(r+1)/2-1). The three finite counting bounds sum to strictly less than one under the contrary edge bound, for all (r,n) in the theorem.

The original source manifest `98aa64194bd34a373d615cc1c115d3fd98909ce0d887379ba29e741a5255583d` passed all four file hashes and an independent exact replay of `python3 -B verify.py | cmp - evidence.json`. The output is byte-identical across 1,101,944 finite checks. The proof does not depend on these regression checks.

A separate, full formalization is in [formalization/](formalization/README.md). Its exact manifest digest is `dc63eb6305dc1fea3b45e2dcadae19b6675893b380fb272c725d7bc43de4e1e6`. The five Lean modules comprise 1,071 lines. They define the literal finite transversal pattern, local density as the minimum of maximum overlap cardinalities, actual injective containment, and actual ordinary saturation. The counting module includes collisions among all ordered tuples, so the proof uses natural-number arithmetic without assigned probability measures.

The reviewer independently checked all twelve formalization file hashes and rebuilt all five modules from source in a fresh temporary directory against Mathlib revision `bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04` and Lean `v4.38.0-rc2`. The complete build output is byte-identical to [formalization/verified-build.txt](formalization/verified-build.txt). The final statements are `Tuza.local_density_one_r` and `Tuza.saturation_lower_power`. Their dependencies reported by Lean are only `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, custom axioms, `native_decide`, or external solver certificates occur in the proof sources. The integer power inequality used by the final theorem is exactly equivalent to the displayed real-exponent bound.

## Priority and scope

Pikhurko's [Results and open problems on minimum saturated hypergraphs](https://opikhurko.warwick.ac.uk/E/Pikhurko04ac.pdf), p. 16, equation (14), states the weaker (O(n^{d(F)})) conjecture. West's [ordinary hypergraph saturation problem list](https://www.dwest.web.illinois.edu/regs/fsaturated.html), Conjecture 2, asks the very special case that this explicit 3-graph refutes. [Faudree, Faudree and Schmitt's updated survey](https://www.combinatorics.org/ojs/index.php/eljc/article/download/DS19/pdf/), Section 5.2, Conjecture 6, states the stronger affine-asymptotic version. Pikhurko's [thesis](https://opikhurko.warwick.ac.uk/E/Pikhurko00thesis.pdf), Section 2.1, distinguishes the monotone saturation problem (which does not require the host to be forbidden-subgraph-free) from ordinary saturation. The present theorem concerns ordinary saturation.

Current primary comparison, December 31, 2026: the [graph saturation nonconvergence result](https://arxiv.org/abs/2612.41430) and [hypergraph nonconvergence result](https://hexagonmath.org/2612.11029v1) concern normalized asymptotics. In the latter's condition C1 (p. 1), every edge has another edge sharing an (r-1)-face, so those patterns have local density (r-1), and their proved order remains (n^{r-1}). The present construction instead has local density exactly 1 and violates the conjectured order. Weak-saturation results do not imply this ordinary saturation statement. The current targeted search of primary author papers, journal sources and public preprints located no equal-scope ordinary-saturation disproof. The theorem's proof is independent of the correctness of these newer comparator claims.

The preserved original files are unmodified. `RELEASE-SHA256SUMS` includes the proof, regression fixture, formalization package, and this separate review.
