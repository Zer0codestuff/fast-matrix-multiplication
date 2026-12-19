# A one-step move from 313 to 312 must replace at least seven products

Fix the A255 ternary algorithm for ordinary 7×7×9 matrix multiplication. Every set of at most six of its original products has tensor rank equal to its size over every characteristic-zero field and over F₂. Thus no 312-product algorithm over any of these fields can retain 307 or more original products. Retaining means equality as rank-one tensors, not equality of chosen factor scalings.

There are 1,269,149,127,585 nonempty subsets of size at most six. The proof does not run that many tensor tests. It uses the two-coloop reduction in [the five-product proof](README.md) to enumerate all candidate minimal supports. This does not bound the rank of the whole matrix multiplication tensor, and it does not rule out one or more rank-neutral moves before a reduction.

## Six-label enumeration

The same circuit join enumerates all binary circuits up to length six. For six distinct projective binary vectors with zero sum, linear minimality only requires excluding a three-vector zero sum: every dependence of size four would leave a dependent pair. The C++ helper sorts the three-word sums and joins the two triples. Distinct repeated labels were expanded after enumerating projective words.

For rational circuits, use the same binary-seed contraction as for five labels. The six-element Hadamard bound is 216 < 1009; hence ranks on the original six columns agree over Q and F₁₀₀₉. Only an independent seed of size two can leave four quotient labels. For four distinct projective directions, project modulo the first two and compare the other two for proportionality. A four-component linear hash saves comparisons, but it never discards genuinely proportional vectors, including those hashing to zero. The helper also checks the actual full projections. The Python verifier checks the native dependence and all six five-label subsets before accepting the resulting circuit.

The search for a minimal support uses its two incident mode circuits per label. If one of its circuits already has size six, the full support is known: check the second-mode incidence requirement on all six slots. Otherwise run the five-label-circuit union search with a ceiling of six. The union gives 377 closed candidates over F₂ and 350 over characteristic zero. All but two binary and three rational candidates pass a native exterior-power flattening. For both common exceptions, a projection of the first factor to three dimensions gives exterior rank 11 against a per-product rank of two. This lower bound transfers from F₂ to characteristic zero by an odd integer minor.

## The exceptional two-path tensor

Only the rational support (39,128,140,235,239,250), zero-based, remains. Number its terms 0 to 5 in that order. The first factors 0,1,2 form a three-line circuit in one plane; 3,4,5 form a three-line circuit in a complementary plane. In the B factor the repeated lines are (0,4) and (2,3); its four distinct lines are independent. In the C factor the repeated lines are (1,2) and (4,5); its four distinct lines are also independent. The independent replay uses rational row reduction directly on the original vectors. The following argument applies to any tensor with this pattern.

Suppose five products suffice. Write X for the C line of terms 1,2 and Y for that of 4,5. The other two C lines occur once, in terms 0 and 3. The four C directions are necessary: the four corresponding A⊗B slices are independent. The slices on the two singleton lines are independent, and only the slice at X has a B component on the line of term 1, while only the slice at Y has one on the line of term 5. Thus two replacement C factors are independent modulo span(X,Y). Choose a projection fixing X,Y and killing those two factors. The projected tensor would have rank at most three.

Choose first-factor bases p,q from terms 0,1 and r,s from terms 3,5. After absorbing nonzero scalars, the four B slices of the projected tensor have the following form, with a,b,c,d all nonzero:

    b0: p(λX+μY) + (cr+ds)Y
    b1: qX
    b2: (ap+bq)X + r(νX+ξY)
    b3: sY.

A tensor of rank at most three has dependent B slices. In any dependence the coefficients of b0 and b2 are both nonzero, by the coefficients on pX and rY and the independence of b1,b3. Looking at pY and rX now forces μ=ν=0; looking at pX and rY forces λ,ξ nonzero.

The four A slices would also be dependent. Only the q slice contains b1 and only the s slice contains b3, so those two coefficients must vanish. For a relation between the remaining p,r slices, both coefficients must be nonzero: p contains the nonvanishing term a·b2·X and r contains c·b0·Y. The b0·X and b2·Y coordinates now force λ=ξ=0. This contradicts B-slice dependence. Hence six products are necessary. The original decomposition gives six.

## Reproduce

From this directory, with C++17 and standard Python:

    c++ -O3 -std=c++17 -Wall -Wextra -Werror join.cpp -o join.run
    c++ -O3 -std=c++17 -Wall -Wextra -Werror quads.cpp -o quads.run
    python3 -B six.py > six-results.json
    python3 -B finish.py

The JSON entries under `unresolved` in the census are the inputs to the last step. [six-complete.json](six-complete.json) gives the final result. No external solvers, source downloads, or random trials are required.
