module

public import MatMulRank.Definitions
public import MatMulRank.Solution
public import YangBounds.Gleich444
public import YangBounds.RectEnd
public import YangBounds.N4Small
public import YangBounds.C425End
public import YangBounds.PlusOneEnd
public import YangBounds.ThreeThreeDichotomy
public import YangBounds.Upper4x2x5

@[expose] public section

/-!
# Solution: proof of the statements of `MatMulRank/ChallengePlusOne.lean`

The definitions `MatMulRank.BilinearAlgorithm` and `MatMulRank.tensorRank` come from
`MatMulRank/Definitions.lean`, whose block of shared definitions is character for character
the block of `MatMulRank/ChallengePlusOne.lean`. This file does not import
`MatMulRank.ChallengePlusOne` (it declares the same theorem names), and it imports no other
statement or solution file except `MatMulRank.Solution`, for the bridge
`MatMulRank.tensorRank_eq_yangBounds` between `MatMulRank.tensorRank` and
`YangBounds.tensorRank`.

The five proofs are those of `PlusOneFamilySolution.lean` of the package
`erkundung/stufe17-vorbereitung/lean/paket-plus-eins/`, character for character, with the same
imports. They only assemble theorems of the imported modules, all stated over
`YangBounds.tensorRank`:

* `yang_plus_one_all`: `YangBounds.Gleich444.rank_four_two_four_eq_26`
  (`YangBounds/Gleich444.lean`) for `n = 4, m = 4`, `YangBounds.C425.n425_rank_ge_final`
  (`YangBounds/C425End.lean`) for `n = 4, m = 5`, `YangBounds.N4.n4_rank_ge_six`
  (`YangBounds/N4Small.lean`) for `n = 4, m ≥ 6` and `YangBounds.Rect.rectangle_rank_ge`
  (`YangBounds/RectEnd.lean`) for `5 ≤ n ≤ m`.
* `stapleton_plus_one_all`: `YangBounds.PlusOne.stapleton_rank_ge` (`YangBounds/PlusOneEnd.lean`).
* `plus_one_bundle`: `stapleton_plus_one_all` for `p ≥ 3` and `yang_plus_one_all` for `p = 2`.
* `three_three_plus_one_ge_five`: `YangBounds.ThreeThree.three_three_rank_ge_five`
  (`YangBounds/ThreeThreeDichotomy.lean`).
* `rank_four_two_five_eq_32`: `YangBounds.Upper4x2x5.rank_four_two_five_le_32`
  (`YangBounds/Upper4x2x5.lean`, under `(2 : K) ≠ 0`) and `YangBounds.C425.n425_rank_ge_final`.

No `sorry`, no own axiom, no `native_decide`.
-/

namespace MatMulRank

universe u

/-- **Yang plus one for all `4 ≤ n ≤ m`**: `(n + 2) m + n − 2 ≤ R_K(⟨n, 2, m⟩)`.
Range: all natural numbers `n, m` with `4 ≤ n ≤ m`. Field: every field `K`. -/
theorem yang_plus_one_all (K : Type u) [Field K] (n m : ℕ) (hn : 4 ≤ n) (hm : n ≤ m) :
    (n + 2) * m + n - 2 ≤ tensorRank K n 2 m := by
  rcases Nat.lt_or_ge n 5 with hn5 | hn5
  · obtain rfl : n = 4 := by omega
    rw [tensorRank_eq_yangBounds]
    rcases Nat.lt_or_ge m 6 with hm6 | hm6
    · rcases Nat.lt_or_ge m 5 with hm5 | hm5
      · obtain rfl : m = 4 := by omega
        have h := (YangBounds.Gleich444.rank_four_two_four_eq_26 K).ge
        omega
      · obtain rfl : m = 5 := by omega
        have h := YangBounds.C425.n425_rank_ge_final K
        omega
    · have h := YangBounds.N4.n4_rank_ge_six K m hm6
      omega
  · rw [tensorRank_eq_yangBounds]
    exact YangBounds.Rect.rectangle_rank_ge K n m hn5 hm

/-- **Stapleton plus one**: `(n + p) m + n − 1 ≤ R_K(⟨n, p, m⟩)`.
Range: all natural numbers `n, p, m` with `4 ≤ n ≤ m` and `p ≥ 3`. Field: every field `K`. -/
theorem stapleton_plus_one_all (K : Type u) [Field K] (n p m : ℕ) (hn : 4 ≤ n) (hp : 3 ≤ p)
    (hm : n ≤ m) :
    (n + p) * m + n - 1 ≤ tensorRank K n p m := by
  rw [tensorRank_eq_yangBounds]
  exact YangBounds.PlusOne.stapleton_rank_ge K n p m hn hp hm

/-- **Bundle**: `(n + p) m + n − 2` for `p = 2` (Yang plus one) and one more for `p ≥ 3`
(Stapleton plus one).
Range: all natural numbers `n, p, m` with `4 ≤ n ≤ m` and `p ≥ 2`. Field: every field `K`. -/
theorem plus_one_bundle (K : Type u) [Field K] (n p m : ℕ) (hn : 4 ≤ n) (hp : 2 ≤ p)
    (hm : n ≤ m) :
    (n + p) * m + n - 2 + (if 3 ≤ p then 1 else 0) ≤ tensorRank K n p m := by
  split_ifs with h3
  · have := stapleton_plus_one_all K n p m hn h3 hm
    omega
  · obtain rfl : p = 2 := by omega
    simpa using yang_plus_one_all K n m hn hm

/-- **`⟨3, 3, m⟩` plus one from `m = 5`**: `6m + 2 ≤ R_K(⟨3, 3, m⟩)`.
Range: all natural numbers `m ≥ 5`. Field: every field `K`. -/
theorem three_three_plus_one_ge_five (K : Type u) [Field K] (m : ℕ) (hm : 5 ≤ m) :
    6 * m + 2 ≤ tensorRank K 3 3 m := by
  rw [tensorRank_eq_yangBounds]
  exact YangBounds.ThreeThree.three_three_rank_ge_five K m hm

/-- **`R_K(⟨4, 2, 5⟩) = 32`**.
Range: the single format `⟨4, 2, 5⟩`. Field: every field `K` with `(2 : K) ≠ 0`. -/
theorem rank_four_two_five_eq_32 (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) :
    tensorRank K 4 2 5 = 32 := by
  rw [tensorRank_eq_yangBounds]
  exact le_antisymm (YangBounds.Upper4x2x5.rank_four_two_five_le_32 K h2)
    (YangBounds.C425.n425_rank_ge_final K)

end MatMulRank
