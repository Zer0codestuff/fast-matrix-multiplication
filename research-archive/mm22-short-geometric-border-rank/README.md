# Full 2×2-by-width multiplication: geometric border rank at short widths

For the full unmasked tensor ⟨2,2,t⟩, over an algebraic closure of characteristic zero or positive characteristic p≥7, the geometric border ranks at widths 1 through 7 are

| Width t | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Geometric border rank | 4 | 7 | 10 | 13 | 16 | 19 | 22 |

The first four entries are exact in **every characteristic**. Width five is also exact in characteristics 3 and 5. Width six is 19–20 in characteristics 2, 3 and 5 with the constructions and lower bound presented here; no equality claim is made at width six in those three characteristics. Outside the table's field scope we do not assert a matching upper at width five in characteristic 2 or at width seven in characteristics 2, 3 and 5.

The all-characteristic lower bound is 3t+1 at every positive odd t and at t=2,4,6. The proof does not give the even-width conclusion at t=8 or in general. These numbers concern **geometric border rank**, not ordinary bilinear rank, arithmetic cost, a masked tensor, or the square multiplication exponent. In particular the ordinary exact rank at width four is 14 in the classical primary source, not 13.

## Proof and audit map

- [Odd widths](proofs/odd-width.md): the top normalized commutator determinant would have to factor into two forms of balanced degree. On the active 2×2 slice space, the irreducible conic's odd power forbids this, also in characteristic 2. Scope independently checked in A1553.
- [Paired Quot limits](proofs/paired-quot-admissibility.md): two limiting term-image quotient sheaves, the equality of their divisorial torsion lengths, and codimension-one normalized determinant equality imply two positivity inequalities. They exclude saturated cost 3t when t=2 or 4. Independently checked by C982 (the quotient/class/torsion geometry and the integer upper tape) and F312 (determinants and positivity).
- [Width-six formal lifting](proofs/width-six-formal-lift.md): a torus-fixed paired equality quotient has two full-width direct blocks. An injective pullback obstruction and a spanning property for corrective maps give a compatible nonzero formal lift, contradicting generic Hom vanishing. Independently checked by C990 (fixed point and Hom/Ext) and F317 (compatible lifting and generic contradiction).
- [Characteristic-seven upper repair](proofs/characteristic-seven-repair.md): the two nonintegral products of the old 11-product corner tape reduce together to a tangent expression. Two finite-difference products replace those terms, not the whole tape. The resulting literal width-six tape is [included](replay/width6-f7.json); reflecting the repaired 11-product corner gives the width-seven upper over the same field.

The source checksums are recorded in [source-sha256.json](source-sha256.json); this archive contains readable mathematical excerpts, coefficient sources and replay, not workflow logs. The proof excerpts have editorial link/scope normalization and need not hash to the original source-note identifiers.

## Exactly replaying the upper constructions

From this directory run `python3 -B replay/verify.py`. The standard-library verifier exactly sums the Laurent coefficients, requiring every negative exponent to cancel and every degree-zero coefficient to be the native matrix multiplication coefficient in the stated format (using cyclic trace relabeling to put the width first). Positive powers are allowed as border error, not mistaken for an exact rank identity. The [saved result](replay/result.json) covers all seven widths, both characteristic-seven full witnesses, and the relevant small-characteristic controls. The mathematical lower proofs are supplied separately; the script does not use a finite-field random test as a lower-bound proof.

## Primary antecedents

- Strassen's seven-product rule is the width-two upper. The width-three ten-product tape is obtained from the two complementary BCLR five-product corners; see [Landsberg–Ryder, equation (2)](https://arxiv.org/abs/1509.08323).
- For width four use Theorem 1 of [Alekseev–Smirnov, DOI 10.4213/spm47](https://doi.org/10.4213/spm47), the integral tape, **not** the separate characteristic-restricted construction. Their Theorems 2–3 also supply the 8-product masked leaf for the 8+8 width-five upper.
- The 11-product masked leaf for the width-six 11+8 and width-seven 11+11 uppers is from [Smirnov, DOI 10.7868/S0044466915040171](https://doi.org/10.7868/S0044466915040171). Its rational coefficient denominators require the named localization; width seven in characteristic 7 uses the distinct repaired leaf above.
- [Conner–Harper–Landsberg](https://doi.org/10.1017/fmp.2023.14) give the width-three exact geometric border rank and discuss the general 3t lower and 3t+1 family benchmark; see also [their preprint](https://arxiv.org/abs/1911.07981). This dossier makes no exhaustive priority claim and does not infer a general even-width result.
