# A generic rank-one moment obstruction for two-column matrix multiplication

Characteristic zero. This is a necessary local-chart condition, not a new
global rank lower for 6×2×8.

Use the notation of F350. For the generic contracted direction (1,t),
partition terms into fixed groups of projectively equal evaluation pencils
λ_r(t). Choose each group representative λ_G(t) so that λ_r(t)=s_r(t)λ_G(t).
In a rank-two group all s_r are constant (the two pencils are scalar
multiples); in a rank-one group take λ_G constant, so s_r are linear
polynomials. Write
  S_G(t)=Σ_{r∈G} s_r(t) W_r ⊗ (b_{r,1}−t b_{r,0}).
This has degree ≤2, as an output-valued linear map on the perpendicular
right input. Call a group active if S_G is not identically zero. At generic
t active residues are nonzero and the distinct λ_G(t) are not proportional.
For generic left pivot a the moment is
  M_{a,t} = Σ_G S_G(t) ⊗ λ_G(t)^2/(a·λ_G(t)).
Correctness gives Σ_G S_G(t)⊗λ_G(t)=0, or M_{a,t}(a,−)=0. Consider its rank
as a linear map from the joint two x-slots and perpendicular right slot to
the output.

**Theorem.** A minimal decomposition of ⟨n,2,m⟩ in characteristic zero (n≥3)
whose generic moment rank is ≤1 has
  R ≥ min{(2n−2)m, 2(nm−3)}.
In particular for 6×2×8, any R≤79 requires generic moment rank at least two.
By the normal-chart inequality of F350, necessarily d·dim W0−rank H ≥2;
at hypothetical R=68 this removes also ρ=l=5, rank H=24, not just H=25.

## Scalar lemma

Suppose
  H(a)=Σ_i c_i λ_i^2/(a·λ_i),  Σ_i c_i λ_i=0,
where every c_i is nonzero and distinct λ_i are nonproportional. If H has
generic rank ≤1, all λ_i lie in one 2D linear subspace. Work over an
infinite algebraically closed characteristic-zero extension. For any
projective line L through two of the λ_i, choose generic a_* annihilating L
but no λ_i outside L. At a_*+ε b the leading ε^(-1) coefficient H_L(b)
is the sum over that line, and has rank ≤1 because vanishing minors
persist in the leading term. It satisfies
  H_L(b)b = V_L := Σ_{i∈L} c_i λ_i.
If V_L is nonzero the image of H_L(b) is the same line k V_L for all
generic b, so each residue λ_i^2 along b·λ_i=0 has image in k V_L,
contradicting two distinct λ_i on L. Thus each V_L=0.
For any i, sum this identity over the h_i projective lines joining λ_i to
every other λ. Every other point occurs exactly once and λ_i occurs h_i
times, so the sum is (h_i−1)c_i λ_i by the global zero sum. Characteristic
zero and c_iλ_i≠0 imply h_i=1. The cases of ≤2 λ are immediate.

## Moment dichotomy at generic t

The rank-zero case was treated in F350, so assume generic rank one. Fix
generic t and an output row of M_{a,t} that is nonzero generically. For any
other output row the moment rank gives a unique rational ratio f(a) to the
reference row, the same ratio for all left and right input entries.
If some ratio is nonconstant, let H(a) be the reference-row symmetric
matrix evaluated at a fixed right input y. Both H and fH satisfy
  ∂_k H_ij = ∂_i H_kj
because each term λ_iλ_j/(a·λ) has completely symmetric derivative.
Subtracting the two identities gives
  (∂_k f) H_ij = (∂_i f) H_kj.
Hence rank H≤1 on a dense open (df≠0 in characteristic zero). Generic y
exposes every nonzero scalar residue of the reference row. A group whose
reference residue vanishes can still contribute elsewhere if f has a pole.
To rule out losing such active groups, choose the reference output
covector generically: each nonzero S_G(t) survives. A nonconstant ratio
exists for such a reference exactly when the output line varies with a.
The scalar lemma then implies that all active λ_G(t) lie in a 2D subspace.

If instead all ratios are constant, the output lies on a fixed line L_t
independent of a. Distinct poles then give im S_G(t)⊂L_t for every group.
Since all conditions are rank conditions in the generic t variable, the
two conclusions are a generic dichotomy (equivalently work over the
algebraic closure of k(t) and specialize at a generic t).

## Cost in the two cases
1. There is a generic t for which the active left evaluation span is ≤2.
   As in F350, inactive rank-two groups contribute zero, and every inactive
   rank-one group contributes identical diagonal contracted-index slices,
   with both off-diagonal slices zero. Write their aggregate as I₂⊗S,
   where S maps k^n⊗k^m to the nm-dimensional output. Their term count is
   at least 2 rank S (sum groupwise right-input flattening ranks).
   Set the left contracted direction to (1,t) with x annihilating the
   active evaluation span, and the right contracted row to (1,0).
   The active contributions are then zero and ordinary multiplication
   gives S(x⊗y)=x⊗y for all such x,y. Thus rank S≥(n−2)m. Active terms
   represent I₂⊗(Id−S), and their count is at least rank(Id−S) by output
   flattening. Therefore R≥2 rank S+rank(Id−S)≥nm+rank S≥(2n−2)m.
2. Generically in t there is a fixed output line L_t independent of a.
   Take one active S_G(t) at a constant generic right input y; its output
   pencil has degree ≤2 and spans L_t generically. The coefficients of
   this polynomial lie in a fixed output subspace U of dimension ≤3.
   Project all outputs modulo U. Every S_G vanishes identically after
   projection, so the F350 groupwise argument applies, even though the
   projected decomposition need not be minimal: zero contribution groups
   can be ignored and each other group costs at least twice the rank of
   its first diagonal slice. The whole first diagonal slice is now a
   surjection k^n⊗k^m→W/U, so R≥2(nm−dim U)≥2(nm−3).

Neither case assumes generic independence of the left pencil factors, or
rational roots of any auxiliary parameter equation. The only restrictions
used in the scalar projective-line count are distinct ray representatives
and characteristic zero.
