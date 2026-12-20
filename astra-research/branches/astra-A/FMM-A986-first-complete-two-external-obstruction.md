# First full chart with two unrestricted exceptional products excluded

Use the A675 rational 313-term identity, keep the 294 untouched outer products, and take as residual the A849 14-product packet plus helpers [17, 236, 243, 244, 249] (zero-based A675 slots). Any rational or complex 18-product decomposition of this residual needs **at least three** terms whose middle factor is outside the original direction inventory. Native multiplicities are unrestricted; no conditions were imposed on the two opposite factors. At most one outside term was already excluded by A978. This is a local chart obstruction, not an unrestricted rank bound or a rank-312 formula.

## Proof layers

1. The 27 exact contraction ranks are from A971. For a fixed potential native capacity vector of total 16 (padding is allowed), subtraction leaves at most two outside terms.
2. An outside pair has a column span and a row span of dimension at most two. If a contraction of rank r receives native capacity k, quotienting out the relevant outside span implies that this span meets the contraction's column or row space in dimension at least r-k. This yields the common-span, three-direct-summand, and Plücker cuts. Specifically, a two-plane's bivector is killed by the exterior square of the quotient map when the plane meets the contraction space, and lies in the exterior square of that space when entirely contained. If the plane has dimension below two, it may be extended to two; a size-two requirement already precludes the lower dimension. The impossible cases have independent modular rank equal to the full bivector dimension, hence no nonzero vector over Q or C.
3. At a full-rank contraction the native factors are confined too; their spaces intersect across all full-rank contractions. Quotienting out these confined spaces yields native dimension and projection cuts. A985 recomputes all geometrical inputs directly from physical coefficients or annihilators; its Plücker rank independence uses prime 103, not the original prime 101. 
4. The two capacity profiles not caught by the modal exclusions are ruled out by the saturated-determinant pencil argument plus exact new face contractions independently verified in A982. The appendix of all branch clauses, FMM-A985-two-external-cover-input-first.txt, is generated from verified ranks and profile checks.
5. The exact integer certificate A986 branches over the minimum number of increments needed to meet an unmet lower bound or at least one branch of an unmet disjunction. It exhausts the chart in **90,899 states** with **432** unique clauses. All clauses are monotone in the padded capacities; upper bounds from native pure-space dimension are expressed as lower bounds on the complements using exact total 16. This replay uses no Z3 and no floating point.

Reproduce with:
```sh
python -B fmm_a985_two_external_independent_certificate.py --limit 1 --tag a-fresh-tag
clang++ -O3 -std=c++17 fmm_a986_general_threshold_cover_verify.cpp -o tmp/fmm_a986_general_threshold_cover_verify
tmp/fmm_a986_general_threshold_cover_verify < FMM-A985-two-external-cover-input-a-fresh-tag.txt
```
The second tested packet and the general rank-312 search remain open.
