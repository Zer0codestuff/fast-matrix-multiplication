# Necessary binary head profiles in a half-integral 16-tape for the DPS paired core

This is on the fixed 8×8×8 coordinate projection of the literal integral D1069 core at (-1,-1,-1), with binary reduction the D961 8×8×8 tensor. Suppose a 16-product decomposition over Q₂ of this projected tensor has whole-atom valuations at least −1. Call exactly valuation −1 atoms poles, and call the other atoms regular. Assume the doubled primitive heads of all poles form **one binary circuit** (only one linear relation, with complete support). Then:

- With no regular term the head marginal dimensions must be a permutation of **(1,8,8)**. In particular any one-circuit realization having at least two head directions in each mode is excluded.
- With one regular term no such tape exists.
- With two regular terms the head marginal dimensions must be **(5,5,5)**. In each mode the two regular residue factors have independent nonzero images modulo the corresponding five-dimensional head marginal. This does not exclude that remaining profile.

This is not a rank lower for arbitrary Q₂ or GF(4), or exclusion of all half-integral length-16 tapes. In particular more than one binary head circuit may occur, and full native 16×16×16 statements require checking that the projected poles still survive as primitive and retain the one-circuit hypothesis.

## Exact binary pair-capacity table

For each of the three unordered modes (A,B), and each subspace X of A* of dimension l, take the largest possible dimension of Y⊂B* such that all tensor coefficients contracted on X×Y vanish in the third mode. Since the annihilator Y is obtained by intersection over any basis of X, enumerate each binary RREF basis of X and use literal tensor coefficients (no field extension). For each unordered pair the exact maximum over X, at l=0,…,8, is
```
f(l) = (8,4,2,1,1,0,0,0,0).
```
The same holds for the reverse pair: the profile is self-conjugate, equivalently b≤f(a) if and only if a≤f(b), and any legal rectangle can swap its row and column modes. The verifier derives the complete table from the pinned 8×8×8 source coefficients; column counts of binary flags are 1,255,10795,97155,200787,97155,10795,255,1. No need to assert simultaneous attainability in all three pairs: only the necessary upper bounds are applied.

## Circuit and first-order support argument

Let P_j be the head marginal in mode j and d_j its dimension. With k regular terms there are m=16−k poles. By the splitting theorem of [Lovitz–Petrov, Theorem 4](https://arxiv.org/abs/2103.15633v2), connectedness of an m-element circuit gives sum(d_j)≤m+1: its total span rank m−1 exceeds sum(d_j−1). This theorem is valid over the actual field F₂.

Lift each P_j to a split saturated Z₂-submodule. After a product's valuation −1 is placed in its scalar, each of its three primitive factor lifts has the form u+2w, with u in this submodule. On the quotient by two chosen lifted P_j's, each doubled pole product is divisible by 4 and hence (before doubling) vanishes after reduction. Thus the original tensor contracted by the two normal spaces is contributed solely by the k regular products. We can also kill the regular products by adding their right-mode residues to P_b, with at most k added dimensions. The exact pair-capacity bound therefore gives
```
8−d_b−k ≤ f(8−d_a)
```
for every ordered pair a≠b. Together with 1≤d_j≤8 and sum d_j≤17−k, direct integer enumeration for k=0,1,2 leaves exactly the three permuted (1,8,8), none, and (5,5,5) respectively. For k=2, if one regular factor is already in P_a, it is killed on the entire 3-dimensional first normal space, leaving one regular term: the bound would require 8−5−1=2≤f(3)=1. If two projected regular factors in A/P_a coincide and are nonzero, restrict to their common kernel of dimension two in the first normal. Both then vanish, requiring 8−5=3≤f(2)=2. Same reasoning in all three modes. A higher-order or mixed-circuit argument would be needed to close the remaining profiles.

Replay the exact table with `clang++ -O3 -std=c++20 f446-replay/verify_F455_binary_pair_annihilator_capacity.cpp -o f446-replay/F455_pair_caps` and stream `f421-replay/residual16_binary_exact_projection.txt` as its sole input. The concise/binary source was checked directly against pinned native D1069/D961 in F421/F442; soundness of the head inequality applies to its literal coefficients.
