# Border-Restriction Packing and Exponential / Super-Exponential Matrix-Product Catalyst Sizes

Self-contained 170-file sealed checkpoint (`ultra-five-divisor-packing/`) covering:
- Divisor-of-slice-minors border obstruction (`MM(6,6,6)` cannot border-restrict to two copies of `MM(4,4,4)`).
- Complete saturated rectangular transport and exact block constructions over every field.
- Full-saturation packet-count, radical, and centroid rigidity under arbitrary border catalysts, plus two-way catalytic cancellation and minimal size-5 catalyst `(2,3)`.
- Exact exponential catalyst size theorem: `pi * sqrt(m) - O(1) <= log2(M_m) <= pi * sqrt(m) + O(log m)` (`CATALYST-EXPONENTIAL.md`).
- General polynomial positivity encoding and super-exponential catalyst size: `log2(log2 M) = (1/4)(log2 N)^2 + O(log N)` (`CATALYST-POLYNOMIAL.md`).

## Verify from an empty directory
```sh
bash verify_all.sh
```
Requires Python 3.10+ (standard library only, offline).
