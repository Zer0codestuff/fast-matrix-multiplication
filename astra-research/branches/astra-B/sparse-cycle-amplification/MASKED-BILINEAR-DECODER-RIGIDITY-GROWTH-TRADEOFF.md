# Stable near-output decoders resist sparse perturbations to low rank

Internal exact structural theorem, real or complex. Consider an ordered bilinear decomposition on a simple mask, with E selected width-w dots, R paired gates and expanded E×R output coefficient matrix C. Denote its total physical entrywise coefficient growth by G. Suppose

    C = L + S + Z,        rank(L)≤h,       nnz(S)=M,

where Z is optional residual. For each original output e and gate g put `A_g=||a_g||₁||b_g||₁`, `G_e=Σ_g A_g |C_eg|`, `Z_e=Σ_g A_g |Z_eg|`, and `Z_* = Σ_e Z_e`. Constants below are absolute. If the decomposition is near-output rank R=(1+o(1))E, w≥2 and G=O(Ew²), then

* in the exact sparse-plus-low-rank case Z=0, in the nontrivial range h≥1, h(1+sqrt(h))=o(E),

      M = Ω(min{Ew, E² / [h(1+sqrt(h))]}).                    (1)

* the same order holds with residual Z whenever `(1+sqrt(h)) Z_* ≤ c Ew` for a sufficiently small fixed constant c (with the original G/ordering unchanged).

Equivalently if each column of S has ≤t entries with tR≤.6 Ew, one necessarily has `h(1+sqrt(h)) (1+tR/E)=Ω(E)`. For near-one R, h≥Ω((E/t)^(2/3)); for one-anchor t=1 this **does not require any extra assumption on the surplus R−E**. Thus a leading-one, near-harmonic-stable readout needs Ω(E^(2/3)) common broadcast directions even if each gate may use an arbitrary single physical anchor and independent signed broadcasts. At effective widths growing polynomially, (1) is a superlinear matrix rigidity lower for sublinear target ranks below E^(2/3) by a fixed power. This is not a Valiant lower bound at linear target rank, nor a lower for arbitrary decoder circuits or floating-point actual error.

## 1. Remove a few expensive anchor rows, not their coefficient variables

Let the high-occupancy set be those rows e with more than `D₀=max(1,ceil(10 M/E))` nonzeros in S. Their number is ≤E/10, so first restrict to all other output coordinates, with their original actual target edges. This does not shrink paired input factor coordinates and does not change any monomial retained or its own diagonal identity. All now-live S rows have ≤D₀ entries. In the case M>.6 Ew the desired (1) already follows (constants only); below assume M≤.6 Ew. The proof is only needed for h≤c₁E for a sufficiently small absolute c₁, accommodating O(h) coordinate tests. For the per-column h-necessity, if h≥c₁E the stated lower on h is already immediate.

Let G=Σ G_e, and take positive coordinate weights

    W_e=G_e if Z_*=0, or W_e=G_e+(G/Z_*) Z_e otherwise.

G_e>0 at all actual nonzero target outputs, and Σ W_e≤2G; when Z_*>0, `Z_e≤(Z_*/G) W_e`. On surviving outputs apply the weighted D-optimal/BSS argument from `MASKED-BILINEAR-BROADCAST-DIMENSION-GROWTH-BARRIER.md` to the column space of restricted L, with W_e as scaling weights instead of G_e. It gives a coordinate test set J of O(h) surviving rows and exact row-reproduction coefficients β_ij satisfying

    L_i = Σ_{j∈J} β_ij L_j,          Σ_{j∈J} |β_ij| W_j ≤ C sqrt(h) W_i.

For complex L, represent each row of a chosen L basis by its real and imaginary coordinates in R^{2h}. Their real span dimension is at most 2h, and the same weighted real row reconstruction reproduces the original complex rows exactly. The resulting β may be chosen real, with changed absolute constants only. Thus complex coefficient signs and phases are harmless; no Hermitian variant of BSS needed.

The transform `P y_i = y_i−Σ_{j∈J}β_ij y_j` on remaining i∉J kills L. `P C=P S+P Z` result still has the identity on the own edge block of every remaining target, since changed outputs j∈J concern wholly different literal pairs. Other diagonals may change; only own blocks matter. The triangle inequality and weights above give

    Σ_i G_i(P S) = O((1+sqrt(h))G),
    Σ_i G_i(P Z) = O((1+sqrt(h))Z_*).

For the first, `G_i(S)≤G_i+Z_i+G_i(L)` would be wrong (L can be huge). Instead use **P S=P C−P Z** and then `G_i(P C)≤G_i+Σ_j|β_ij|G_j`; the row weights bound that directly. The second follows from `Z_j≤(Z_*/G)W_j` and the row reconstruction budget. If Z_* is large, keep `G+Z_*` in the first upper rather than assume it ≤G; the stated useful residual regime makes it ≤G up to constants since G≥Ew. Nothing has to be assumed about norms of L itself.

## 2. At most O(h D₀) sparse columns become dense helpers

A column of S with zeros on the pivot set J experiences no broadcast from P: it remains supported on its surviving sparse coordinate rows. The number of other columns (declare all of these counted helpers) is at most Σ_{j∈J} nnz(S[j,:])≤O(h D₀). This is the reason to discard high-occupancy anchor rows before choosing the BSS test set. In particular with one anchor per gate no term whose row occupancy is huge can force the helper count to depend on R−E. For each surviving own edge i, p_i discounted ranks is at most the number of uncounted sparse atoms supported there, hence Σ p_i≤M.

The coefficient tensor of P S differs from the exact transformed target by the P Z contribution. Use `τ(Mblock)=Σ min(σ,1)` on each own width-w block. Each error block's τ is ≤ its matrix nuclear norm and then ≤ G_i(P Z) by triangle inequality. Thus the usual own-block debit (see `MASKED-BILINEAR-OUTPUT-FOOTPRINT-NEAR-MINIMAL-GROWTH.md`) uses `q_i=(w−p_i−G_i(P Z))_+` in place of `(w−p_i)_+`. Global deficit

    Q≥(E−E/10−C h)w−M−O((1+sqrt(h))Z_*).

For h≤c₁E, M≤.6 Ew and the stated residual tolerance, Q≥c₂ Ew for fixed c₂>0. The independent physical Cauchy over helpers proves `Q²≤(#helpers) · Σ_i H_i`, with H_i their growth in P S. The above bounds imply

    (Ew)² ≤ O( h (1+M/E) (1+sqrt(h)) G ).

Divide by G≤C' E w²; if M/E small and h large enough, this leads to the quantitative contrast in §3. Per-column t-sparsity gives M≤tR and thus the claimed bound on h whenever tR≤.6 Ew (and if not in the nontrivial small-h domain the h conclusion is automatic).

## 3. Exact consequence and the baseline term

The directly proved total-sparsity inequality is

    1+M/E ≥ Ω( E/[h(1+sqrt(h))] )       when h≤c₁E, M≤.6Ew.

**Do not drop the `1` when the right side is bounded.** Consequently (1) in its nontrivial intended form applies for `h(1+sqrt(h))=o(E)` (in particular h=o(E^(2/3))), or more generally when the right side exceeds an absolute constant depending on the growth constant. This is the precise asserted rigidity range: it yields `M=Ω(E^2 / [h(1+sqrt(h))])` in that range unless M was already Ω(Ew). For h≥Ω(E^(2/3)) this proof imposes **no nonzero M lower in general**, and no linear-rank rigidity is implied. The h necessity for fixed t remains valid for all h because large h already meets it. The exact theorem statement should always be read with this rank restriction for (1), not as a claim for a rank cap equal to E.

Compare the standard sparse perturbation interpretation of rigidity from [Valiant's original line of work](https://doi.org/10.1007/3-540-08353-7_135) and [Chou–Golovnev's recent survey notes](https://golovnev.org/rigidity/notes13.pdf). The input-dependent condition here is on a decoder of an exact bilinear multiplication algorithm and its absolute coefficient growth, and the target rank regime is strictly sublinear. No explicit rigidity construction for arbitrary real matrices, generic linear circuit size lower, or numerical roundoff conclusion follows. Proof components are weighted spectral sparsification, sparse occupancy filtering, and the selected own-block stability debit; no hidden assumption of a bounded density or a specific gauged-mask family.
