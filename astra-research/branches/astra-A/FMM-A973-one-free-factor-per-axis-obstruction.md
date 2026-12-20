# Exact 19-to-18 packet obstruction with one unrestricted factor

The starting point is the 313-term rational identity A675. Fix the 294 untouched outer products, and take as the residual the 14-product packet A849 together with five specified helpers. There are eight five-helper selections in this experiment; see the A971 data. This is a local restriction of the exact 312 target.

For an axis, let the native lines be the projective factor directions in the 19 original products. In A971, a rank-18 expression must use **at least two products outside the native lines** on the middle axis, in each of the eight selections. Multiplicities on native directions are wholly arbitrary. The unrestricted product may have any three rational or complex factors. This result is therefore not tied to slots, coefficients, or the choice of opposite two factors.

## Certificates

Let (x_i) represent the native lines and (M_i) their original grouped matrices. For any functional (f), (M(f)=\sum_i f(x_i)M_i). If at most one product is unrestricted and (m_i) counts the other products, then
[
  \operatorname{rk}M(f)\le 1+\sum_{f(x_i)\ne0}m_i .
]
Under equality with a positive rank, the unrestricted product is active and both its paired directions belong to the column and row spaces of (M(f)): the sum attains the sum of ranks of its rank-one summands. Thus a collection of tight contractions whose column or row spaces have zero common intersection yields a disjunction: **some** contraction in the collection must instead have native capacity at least its full rank. All contractions used are rational. Lower matrix ranks and zero intersections are unchanged on extension to complex scalars, and the capacity argument is independent of the field extension.

A971 enumerates all minimally supported contraction directions by the kernel on the native line bank and exports integer coefficient vectors. For the middle-axis hybrid, 492 geometric clauses were generated in total, with no speculative blocks. A972 independently reconstructs the original grouped contractions directly by physical slot coefficients in SymPy, verifies the ranks and annihilator spans of every such clause. A973 independently branches on the monotone budget clauses (without Z3) and exhausts all eight covers in between 2,816 and 8,972 states apiece. The fully native case is independently closed in all 24 charts by exact rational dual witnesses or a tiny integer cover. Nothing is claimed for arbitrary rank-18 directions or about global rank.

Reproduce with:
```sh
python -B fmm_a971_all_cocircuit_native_line_hybrids.py --seconds 100 --axes 1 --limit 8 --external 1 --models 140
python -B fmm_a972_verify_native_line_cocircuits.py FMM-A971-cocircuit-native-line-hybrids-e1-axis1-offset0.json --tag independent-example
python -B fmm_a973_independent_hybrid_cover.py FMM-A971-cocircuit-native-line-hybrids-e1-axis1-offset0.json --tag independent-example
```
The census generator uses exclusive output paths; rerun in a spare project directory or use unused tags where exposed.
