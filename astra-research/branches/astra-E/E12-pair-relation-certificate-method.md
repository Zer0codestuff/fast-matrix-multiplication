# E12: analytic seven-term completion of the five-cut family

For every integer d≥13, over ℚ,

`R_Q(<2d−5,2d,2d>) ≤ R_LITA(2d)−39d−18`.

The full exact rational-function certificate is `five-cut-symbolic-relations.json`. Both long pair identities hold coefficient-by-coefficient in Q(m), where m=d−6, on 9,123 and 9,214 row orbits respectively. The 341 first-relation coefficients have only six distinct functions, and the 326 second-relation coefficients have only sixteen. Their only possible nonconstant denominator is m+5, with a root outside the domain. The first dependency deletes three fixed terms; the two local merges each have coefficient −1; the second dependency deletes two further fixed terms. These seven terms are distinct and are not among the 284 orbits already removed in E11. They add to the proven five-cut saving 39d+11.

The solver logs are `five-cut-symbolic-relations.log` (first) and `five-cut-symbolic-relations-resume.log` (second); no numerical extrapolation acceptance criterion was used. Recompute the certificate from its static functions, without solving or using the specialization samples, via `SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B verify_symbolic_relations_certificate.py`.

After the five-cut theorem E11, each surviving raw rank-one term gauge is fixed on each `S_m` orbit. The remaining rank reductions are certified symbolically as follows.

For one factor `j`, consider the sum of tensor products of the other two factors of every member of term orbit `T`. Let `ρ` be one equality orbit of a pair coordinate, which has four vertex slots and their colours. Let `a` be the number of named ordinary vertices in a representative of `T`, and `b` the number of ordinary labels in `ρ`. Write `(m)_e` for the falling factorial. The coefficient of the orbit sum, at a chosen coordinate in `ρ`, is

```
              |T(m)|         (m−a)_h
A[ρ,T](m) = ----------- Σ_h --------- Σ_{x∈X(7,ρ,h)} (F_r(T,x_r) F_s(T,x_s)) .
                (m)_b        (7−a)_h
```

Here `|T(m)|=(m)_a/σ`, with `σ=3` only for an all-ordinary cyclic cube tag, otherwise 1. `X(7,ρ,h)` consists of pair coordinates over seven concrete ordinary labels which canonicalize to `ρ`, and which use `h` distinct ordinary labels outside the source representative. The values `F_r,F_s` in that inner sum are **rational functions of formal m** evaluated using the E11 coefficient functions, not numeric values from d=13. Seven names cover every possible pair, because a source term contains at most three ordinary names and the two factors together introduce at most four. The ratio `(m−a)_h/(7−a)_h` changes only the multiplicities of fresh names. Dividing by `(m)_b` follows by double counting all orbit-terms and all orbit-row coordinates, since the total is invariant in the row. This is equivalent to explicit summation over the full label set for every `m≥7`.

The sparse columns are constructed before solving. For each of the two long dependencies, choose a candidate set of tagged orbits from the prior finite FMM recipes, and normalize prescribed drops to make the third factor vanish exactly. Solve a square specialization at several m to propose a rational function for every free coefficient. These specializations are only a search device; accepting the candidate requires every coefficient orbit of the total residual to be **zero in Q(m)**. For extension to all integer `m≥7`, check every denominator for poles in this domain. The resulting saved coefficient functions are a certificate; `verify_symbolic_relations_certificate.py` verifies them without interpolation or row selection.

Given `Σ_i c_i x_i⊗y_i=0` and `c_p=1`, replacing the third factor `z_i` with `z_i−c_i z_p` gives the original tensor while deleting pivot `p`. Each additional prescribed coordinate-wise proportionality `z_i=c_i z_p` deletes another term. If two pair forms are proportional by `q` (kept pair divided by pivot pair), their merge uses coefficients `1,-1/q`, giving the same update. Exact symbolic verification checks the residual identity, the coefficient proportionalities, and that every dropped tag is distinct from previous cuts and merges.

D observed that the double-count ratio `(m)_a (m−a)_h/(m)_b` regularizes to `(m−b)_(a+h−b)`; when m is small, ignore nonexistent row classes and the polynomial gives zero for absent term orbits on existing rows. This and a sum-based rather than mean-based E11 fill can extend the argument down to d=6. The theorem above uses the original audited domain d≥13.
