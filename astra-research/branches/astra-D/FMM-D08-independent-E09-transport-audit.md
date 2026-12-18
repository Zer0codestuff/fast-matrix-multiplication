# D08 — Independent audit of E09–E10 three exact rectangular bounds

The three E files (read-only inputs) describe ordered rational bilinear
identities; all terms are nonzero. The audited applications are:

| format | products | coefficient equations | prior rational closure including local 55 and formulas | saving | external-only rational closure |
| --- | ---: | ---: | ---: | ---: | ---: |
| 29×34×34 | 16,085 | 1,123,858,576 | 16,286 | 201 | 16,290 |
| 31×36×36 | 18,928 | 1,614,110,976 | 19,207 | 279 | 19,211 |
| 33×38×38 | 22,083 | 2,270,713,104 | 22,537 | 454 | 22,673 |

Independent exact check: separate Python parser and C++ kernel
`verify_u128.cpp` accumulate A-first slices of the cleared matrix
multiplication tensor in unsigned Z/(2^128). The exact Python bounds
for |any residual coefficient| are respectively 15,774,738,941,886,048,000;
993,448,017,810,348,834,816; and 81,749,349,215,073,152,928.
Each is strictly below 2^128. Hence the zero residue is an exact
certificate over Q. All 5,008,682,656 coefficients are zero; the complete
hashes, ranks, bounds and support are in `audit_E128_result.json`. The
first result was also checked in W slices modulo 2^64 independently of
E's original signed exact verifier. Reproduce (in this directory):

```sh
clang++ -O3 -std=c++17 verify_u128.cpp -o verify_u128.run
python3 -B audit_E128.py audit_E128_result.json ../astra-E/{29x34x34_m16085,31x36x36_m18928,33x38x38_m22083}_Q_orbit_transport.txt.gz
clang++ -O3 -std=c++17 audit_E_close.cpp -o audit_E_close.run
python3 -B audit_E_scope.py
```

The previous repository snapshot alone was limited to coordinates 32.
The independent closure above rereads the dated raw materials and checks
caps 36, 40, 48, and 64 (both strict Q/Z and permissive filename variants)
using fixed-point crop, split, and Kronecker bounds. An indexed larger
seed may always first be cropped into the cap. The same three targets
are stable at all caps where defined. The strict comparison uses
`class: Q` for the influential [Orly certificates](https://github.com/avivorly/matmul-explicit-schemes)
2,096 for 4×29×30, 2,236 for 4×29×32, 2,390 for 4×31×32
(the strict E variant had omitted these valid rational leaves). For the
first two targets the cost identities from the winning compositions are
(185+2236+2096+11769=16286) and (359+2390+2390+14068=19207)
respectively. The third uses the existing first-two-cut formula at
36×38×38 and plain cropping. The source hashes and derivation trees are in
`audit_E_closure_result.json`.

No direct matching entry was found in the dated [Lille](https://fmm.univ-lille.fr/),
[digest](https://github.com/sedoglavic/fmm_digest),
[Perminov](https://github.com/dronperminov/FastMatrixMultiplication),
[MatMulCatalog](https://github.com/solven-eu/matmulcatalog), and Orly tables.
The [published LITA even square formula](https://github.com/khoruzhii/lita)
gives 16,766, 19,648 and 22,842 at the respective square dimensions.
[He's public exact oblique method](https://github.com/heht24-cyber/fmm-oblique-records)
uses restriction and dependence reduction but publishes explicit formats
only through largest coordinate 30. The literal E certificates result from
transporting five local restrictions and rational dependence pivots to
new sizes, not from already tabulated output, direct cropping, plain
composition, or mere polynomial extrapolation.

These are new upper bounds versus the identified references, on the same
characteristic-zero noncommutative rank question, but with scoped rather
than worldwide proof of novelty. The 1.23%, 1.45%, and 2.01% gains are on
three formats in one family. They do not prove minimality, a running-time
gain, a new asymptotic exponent, an infinite family, or a new 7×7×9
result. They are of the same kind as a fixed-format 313 upper bound, but
only over Q (not the same coefficient ring), at less standard sizes, and
as a continuation of an already-existing five-cut framework.
