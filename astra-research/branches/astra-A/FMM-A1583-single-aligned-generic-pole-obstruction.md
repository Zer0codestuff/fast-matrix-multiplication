# A1583 | One aligned perturbation imposes a proper closed pole condition

Local to A1463's hypothetical rank-14 completion U of the active 21-product core of the 6³ rank-153 algorithm. If a_A=τL_A, write 
```
σ = τ−δ_Aδ_B,  b = a_B−δ_Bδ_C L_B,  c = a_C−δ_Aδ_C L_C.
```
On the open where σ and b are nonzero, a necessary leading-octic condition cuts out a **proper Zariski-closed exceptional subset** (all three cyclic rotations). When δ_B=0 it cuts out a proper locus of a_B directions and is independent of every a_C, δ_A,δ_C. This is not a uniform exclusion of the single-aligned chart. The branch σ=0 can have rank-one slice and is only partly covered by A1577.

## Pole expansion and certified properness

Set s=λ+δ_B in the necessary rank-13 pencil A1534. It becomes
```
D(s)= C* + L_A ( (−σ b/s−δ_A b−σδ_C L_B) L_C + s L_B c ),
C*  = C−δ_B L_A L_B a_C .
```
In the A-held contraction data of A1578, reference f and u,v kill L_A, with w(L_A)=1. Thus the reference and the two slices of C* agree with those of C. Write the pole coefficient scalar as 1/s and consider the commutator 8-minor on a regular baseline consisting of C* and the term s L_A L_B c. Its update is the commutator of a fixed linear combination of X,Y with the rank-one matrix (−σ b−sδ_A b−sσδ_C L_B)L_C^T C_f^{-1}, and hence has rank ≤2. The normalized s² determinant limits to σ² times the **quadratic coefficient** P(b,δ_B a_C) of the corresponding 8-minor for C*+t L_A b L_C. Absorbing the two regular L_C terms inside the numerator of the pole is crucial: it makes the leading formula independent of them even if a naked determinant expansion uses many columns.

If rank(U)≤14, each D(s) has rank≤13. The balanced quartic-product cone is closed, hence this leading octic P must vanish or factor into two quartics. Equivalently a necessary, weaker algebraic condition is that the degree-14 derivative Macaulay rank is at most 104 (A1566). The entries in this matrix are polynomial in b, δ_B a_C since the reference stays fixed. At δ_B=0, it becomes a condition only on the leading b direction. For every cyclic rotation A1580 finds a concrete vector whose Macaulay rank is 105 modulo 1009; A1583 independently recomputes the octic via 45 exact rational evaluations and obtains rank 105 modulo **101**. This proves properness both in the δ_B=0 fiber and in the full parameter family.

## Limits observed, not yet promoted

Leading tests need not obstruct near b=L_B. A1581/A1582 compute rational intersection conditions from the two fixed-axis tests at that point, and retain exactly one candidate projective tangent direction in each mode (combined 35² possible partitions leave 25,75,25 one-dimensional candidates, respectively). Testing along those affine tangent lines gives octics with small factor degrees, so simply taking more first derivatives of the same two leading tests is not a proof of uniform exclusion. Next try eliminating the residual line by its first-order pole equation, retaining the regular nuisance c explicitly; its rank-two matrix can contribute to the derivative even when it did not contribute to the leading term.

Artifacts: `FMM-A1580-single-aligned-pole-leading-octic-result.json`, `FMM-A1583-single-aligned-pole-independent-result.json`, `fmm_a1583_single_aligned_pole_independent.py`. No rank-152 witness.
