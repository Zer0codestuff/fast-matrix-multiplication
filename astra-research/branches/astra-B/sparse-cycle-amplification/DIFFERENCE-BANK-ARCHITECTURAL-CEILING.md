# A ceiling on the binary affine-subgroup bank model (not tensor rank)

For G=F₂^L suppose S⊂G and for every t∈G there is a d-dimensional
subspace H_t such that t+(H_t\{0})⊆S. Then
```text
  |S|≥ sum_{j=0}^{d-1}binom L j.
```
This is the elementary finite-field Nikodym polynomial argument,
not a new polynomial-method result. Its consequence for the audited
C893 architecture is that the asymptotic thin exponent is at most
0.1135461 when using the stated RS private charge **and billing the
entire w² bank**. C893's 0.1037593 is close to this particular ceiling.
No bound on more general affine banks, selective lane billing, or
unrestricted bilinear algorithms is asserted.

**Proof.** The multilinear binary polynomials on G of total degree
<d have dimension (sum_{j<d}binom L j). If a nonzero such
polynomial vanishes on S, then for every t outside S it restricts on
the affine plane t+H_t to a function on F₂^d supported only at the
origin. Substitution of affine forms, followed by multilinear
reduction, cannot increase total degree. A nonzero binary function
supported at just the origin has unique polynomial representation
(prod_{j=1}^d(1+x_j)), of degree d, by the uniqueness of
multilinear polynomials on the binary cube. Thus the restriction
also vanishes at t. This forces the original polynomial zero
everywhere, contrary to uniqueness. Restriction to S is injective,
proving the count.

Let N=2^L, w=N^(α+o(1)), and d/L=γ+o(1). The C893 type of
billing is
```text
  N²[1+(w-1)2^{-d/2}+w² |S|/N].
```
For the displayed overhang to tend to zero the private term forces
γ≥2α. If γ≥1/2, the bank cannot be small enough for any α>0.
Otherwise the polynomial lower bound gives
(|S|≥2^{(H_2(γ)-o(1))L}); hence the bank term needs
(2α+H_2(γ)≤1). Since H₂ is increasing below half, a necessary
condition is (2α+H_2(2α)≤1).
The unique positive root of x+H₂(x)=1 in (0,1/2) is
x≈0.2270921952193482, so α≤x/2≈0.1135460976096741.
This ceiling remains valid for any choice of subsets S and any
affine-subgroup certificate with the fixed dimension d; it is
specific to charging the full bank and that private tape, not a
general lower bound on multiplication complexity. Basic polynomial
background: Zeev Dvir's finite-field Kakeya/Nikodym survey,
https://www.cs.princeton.edu/~zdvir/papers/Dvir-survey.pdf, §4.2.
