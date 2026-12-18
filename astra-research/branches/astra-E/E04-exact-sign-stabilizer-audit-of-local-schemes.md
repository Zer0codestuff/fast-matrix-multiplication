# E04. Exact coordinate-sign stabilizers of the existing rational FMM files

Read-only audit of all 55 explicit rational rectangular schemes already present under `fmm/schemes`, without copying or editing the inputs. This does not reverify their rank records or alter any algorithm. In the **supplied coordinate bases**, none has a nontrivial independent coordinate-sign symmetry of its projective summand multiset (after quotienting the three ineffective uniform signs). This does **not** preclude a sign subgroup appearing after independent non-diagonal base changes; that stronger question requires a separate invariant test.

## Exact finite algorithm

For roles I,J,K of sizes m,n,p, independent row and column signs act on coordinate A_ij by `s^I_i s^J_j`, B_jk by `s^J_j s^K_k`, and C_ki by `s^K_k s^I_i`. Each sign coordinate is represented by a bit over F2 (only the bit arithmetic is mod two; the underlying decompositions are rational). Split every simple line into three factor lines; normalize each by absolute gcd and a positive first nonzero coordinate. The absolute primitive coefficients and support define a class; within a class store a multiset of relative sign vectors. Under any diagonal sign change, all sign vectors of that class are translated by the same linear map P from the m+n+p role bits.

A finite multiset's translation stabilizer is checked exactly: a candidate translation must move one selected sign vector to another vector in the class, and all multiplicities must be preserved. The allowed translations form a subspace, even for classes with repeated lines. Reduce P modulo that subspace and intersect the kernels across classes by binary elimination. The three uniform role signs are always in the kernel and any remaining dimension would be an effective symmetry. This is a maximal group computation in the specified bases, not a random test of sign generators.

## What the actual supplied files show

Across **470,797 products in 55 schemes**, there were no repeated absolute/support signatures. Each sign automorphism consequently has to fix every projective product line individually. For **51** schemes a single identified summand already reduces the sign group to the ineffective three uniform signs; three require two summands and one needs three. The example charts include 13×14×14 at 1537, 25×30×30 at 11271, and 27×32×32 at 13538. The JSON gives forcing summand row numbers, the rank decrease and the exact binary kernel masks for every source file. Only the needed constraints are applied because once the bare gauge kernel is reached no other class can reduce it further.

Independent checks enumerate all 64 role sign choices on the ordinary 2×2 coordinate scheme and E03's seven-product reflection-equivariant scheme. They give group sizes 64 and 16 respectively, agreeing with the symbolic solver (independent roles: the reflection kernel has one dimension beyond the ineffective three).

Reproduce from here:

```sh
python3 -B existing_sign_symmetry.py --all | cmp - existing-sign-symmetry.json
```

This only reads the existing compressed factor archives under `fmm/schemes`. No network or new tensor-rank search is used. It offers a concrete distinction between E03's intended residual symmetry and the stronger rational schemes supplied by the user. Determining a hidden conjugate sign group requires checking the projective automorphism group under arbitrary role bases, not just coordinate signs.
