# F410 — Field-uniform prior control for the nonsymmetric graph tensor

The all-field ordinary/non-symmetric analogue of F408 follows by a short extension of Ganz's [2612.02657v1](https://hexagonmath.org/pdf/2612.02657v1), §3, and [2612.05202v1](https://hexagonmath.org/pdf/2612.05202v1#page=57), Theorem 9.3. This control distinguishes F408's useful new restriction (literal symmetric simultaneous-field tensors) from a result already implicit in the corresponding complex theorem. No novelty or publication claim. No ordinary dense matrix multiplication assertion.

For an oriented simple graph with no isolated vertices, let
\[
      T_G=\sum_i \big((e_{a_i}+e_{b_i})\otimes f_i+e_{b_i}\otimes z\big)\otimes c_i .
\]
This is a fixed three-way concise binary array. Write \(\tau\) for minimum vertex cover and \(m=|E|\). A cover gives an exact signed tape of length \(m+\tau\) over **any** coefficient ring: choose one covering end per edge; if it is b the written summands already isolate the correction at b; if a, use \((e_a+e_b)\otimes(f_i+z)-e_a\otimes z\). Combine corrections at common covering endpoints in the third mode. This includes any field.

For lower bounds in positive characteristic, the only potentially bad reference is Ganz's all-ones normalization, not the argument. Over the algebraic closure, choose any u with \(u_{a_i}+u_{b_i}\ne0\) on every edge; it exists since these finitely many nonzero linear forms cannot cover the infinite field. In the top diagonal block divide row i by that value. Keep the final row \(w_i(x)=x_{b_i}\). The characteristic-free common-plane argument in F408 §2 gives a plane of codimension at most \(k=r-m\) on which
\[
     x_{b_i}(y_{a_i}+y_{b_i})=y_{b_i}(x_{a_i}+x_{b_i}).
\]
The term \(x_{b_i}y_{b_i}\) cancels without using 2; the two endpoint coordinate functionals on that one plane are linearly dependent for every edge. The restricted coordinates span the dual of the plane; extract a basis of them. Its labels form an independent set (no dependent pair in a basis), so \(\tau\le k\). Thus ordinary rank, geometric border rank, and base-field split Laurent border rank all equal \(m+\tau\) over every field. For the split version the geometric lower alone suffices to keep the conclusion, even when the chosen u is not in the base field; the integral exact upper specializes.

Consequently the E3SAT-5 triangle-conflict graph from Ganz (three literal occurrences per clause, pairwise conflicts within each clause, complementary occurrences joined globally) gives the same promise factor \(1+5\epsilon/43\) up to harmless endpoint slack in all fields. Here \(\alpha(G)\) equals the maximum number of satisfied clauses, any assignment selects a true literal in each satisfied clause and any independent choice can be extended consistently. For h clauses, \(m\le33h/5\) and YES has \(\tau=2h\), while NO has \(\tau\ge2h+\epsilon h\). This exact nonsymmetric control needs neither the CW formula nor any of its Boolean gadgets. F408 does require more to maintain full symmetry and concision.

