# C1157. Explicit rational 23-product degeneration of real octonion multiplication

**The real division octonion multiplication tensor has real Euclidean border rank at most 23.** More strongly, the standard rational Cayley–Dickson tensor has an explicit length-23 decomposition over Q(t) with value O+t²E for a fixed rational tensor E. The same coefficient identity gives a geometric/Laurent upper in every characteristic other than 2 for the corresponding Cayley–Dickson table. This is an approximate rank bound, **not an exact 23-product multiplication formula**.

Self-contained replay: `python3 verify_C1157_octonion_rational_23_self_contained.py` (stdlib only, SHA-256 39aa3d0b821fa13a824545fe0b74f13ab6f6b08b59f9d35357144c0914230dd1). Certificate `C-FMM-1157-SELF-CONTAINED-23-CERT.json` SHA-256 1d9b7683164b85518c40783916aba7a9b26c373de9e6730fc84bdc30b4b9b891. The verifier constructs the octonion target independently from quaternion multiplication, then checks all 512 integer constant coefficients and 1024 exact specialization coefficients of the complete Laurent tape. No numerical data, installed algebra stack, external source, rank heuristic, or trust in a numerical root is required.

## Explicit formula

Order standard Cayley–Dickson coordinates by (0,1,2,4,3,6,7,5) and negate the new coordinate corresponding to old index 7 (new index 6). In this basis let g cycle imaginary indices 1,...,7 positively while fixing 0; let P(x,y,z)=Σ_{j=0}^6 (g^j x)⊗(g^j y)⊗(g^j z). Set the raw integer rows

    A0 = (−1,−1,−1, 3,−1,−1,−1,−1)
    A1 = ( 0, 0, 0, 1, 0, 1, 1,−1)
    A2 = (−1, 3,−1,−1,−1,−1,−1,−1)
    F0 = ( 1,−1, 1, 1,−1,−1,−1, 1)
    F1 = (−1, 1,−1,−1,−1, 1, 1,−1)
    F2 = ( 1, 1,−3,−3, 1, 1, 1,−3).

Put D=(g²A0,g⁴A1,g A2), e=e0, h=e1+...+e7. The exact coefficientwise identity is

    16 O = dP_A(D) + P(F)
           + (e+h)⊗(e−h)⊗(5e+h)
           + 2(3e−h)⊗e⊗(3e−h).

The right derivative is the ordinary derivative of the trilinear orbit expression (one D leg at a time). Replace it by

    [ P(A+tD) − P(A−tD) ] / (2t) = dP_A(D) + t² P(D).

After dividing by 16, this gives 14 simple terms for the paired orbit, 7 for the finite orbit P(F), and 2 final simple dyads; limit O and error t²P(D)/16. The exact two fixed factors follow also from the remaining 2×2×2 slice pencil in basis e,h: det(M0+x M1) is (x−3)(x+1)/16 before clearing the scale of O, so no extension is needed for the rank-two remainder. The explicit two dyads above are what the replay actually uses.

Discovery route, not a proof dependency: numerical cyclic-seven orbit fitting approached a Laurent boundary with two divergent nearly cancelling orbits and one bounded orbit. Refit the limiting derivative, align its seven-shifts, and recover the rational small rows using Fourier Gauss period ω+ω²+ω⁴=(-1+i√7)/2. The rounded numbers were discarded in favor of the integer tape above; the 512 exact coefficient comparisons prove the exact identity independently.

## Prior and scope

- [Jain, arXiv:2608.16649v1, §§1/3](https://arxiv.org/html/2608.16649v1) proves ordinary real rank at most 25 by a certified real Krawczyk solution and ordinary lower at least 18. An ordinary rank upper implies the same border upper but is a different metric; C1157 does not contradict or beat the exact 25-product record in its own category.
- [Warren D. Smith, 2004 preprint, §29, printed pp.58–59](https://rangevoting.org/WarrenSmithPages/homepage/nce2.pdf#page=58) reports computer residuals for 22, 23 and 24 and suggests an apparent 22-multiplication epsilon formula. That discussion gives neither coefficients nor an exact identity/nonzero-parameter limit proof; the author explicitly defers the search method. It remains relevant numerical prior art. Do not claim C1157 beats a verified rank-22 construction, or infer exact/border rank from those residuals.
- [Doležálek–Pielasa–Wu, arXiv:2607.18898, Example 16](https://arxiv.org/abs/2607.18898) computes geometric rank of the complex octonion multiplication space, which is not secant border rank. This is only a comparator about distinct tensor metrics.
- For real division octonions C1078 supplies a lower 17 in this workspace. The current independently checked standalone interval from these local arguments is therefore 17≤real Euclidean border rank≤23 (until any better proof is established), not equality. The old 22 numerical suggestion motivates seeking a better exact certificate.
