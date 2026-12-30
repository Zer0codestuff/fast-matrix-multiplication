import KoszulFive
/-! Decomposable bivector wedge-kernel, valid in characteristic two.
The proof uses ordered triples and a nonzero 2-by-2 coordinate minor. -/
namespace M3Native
variable {K : Type*} [Field K]

def detThreeColumns (x a b : Fin 5→K) (i j k : Fin 5) : K :=
  x i*(a j*b k-a k*b j)-x j*(a i*b k-a k*b i)+x k*(a i*b j-a j*b i)

theorem triple5_cover (i j k : Fin 5) : i=j∨i=k∨j=k∨
    ∃ t : Triple5,
      (i=tLo t∧j=tMid t∧k=tHi t)∨(i=tLo t∧j=tHi t∧k=tMid t)∨
      (i=tMid t∧j=tLo t∧k=tHi t)∨(i=tMid t∧j=tHi t∧k=tLo t)∨
      (i=tHi t∧j=tLo t∧k=tMid t)∨(i=tHi t∧j=tMid t∧k=tLo t) := by
  revert i j k
  decide

theorem wedgeTwoFive_det_zero {x a b : Fin 5→K}
    (h : wedgeTwoFive x (wedgeOneFive a b)=0) (i j k : Fin 5) :
    detThreeColumns x a b i j k=0 := by
  rcases triple5_cover i j k with rfl|rfl|rfl|⟨t,ht⟩
  · simp [detThreeColumns]
  · simp [detThreeColumns]; ring
  · simp [detThreeColumns]
  have he := congrFun h t
  change detThreeColumns x a b (tLo t) (tMid t) (tHi t)=0 at he
  rcases ht with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact he
  all_goals unfold detThreeColumns at he ⊢
  · linear_combination -he
  · linear_combination -he
  · linear_combination he
  · linear_combination he
  · linear_combination -he

theorem wedgeTwoFive_in_decomposable_plane {x a b : Fin 5→K}
    (h0 : wedgeOneFive a b≠0) (h : wedgeTwoFive x (wedgeOneFive a b)=0) :
    x∈Submodule.span K ({a,b}:Set (Fin 5→K)) := by
  obtain ⟨p,hp⟩ : ∃ p,wedgeOneFive a b p≠0 := by
    by_contra! h
    apply h0
    exact funext h
  let i:=pLo p
  let j:=pHi p
  let D:=a i*b j-a j*b i
  have hd : D≠0 := hp
  apply Submodule.mem_span_pair.mpr
  refine ⟨(x i*b j-x j*b i)/D,(a i*x j-a j*x i)/D,?_⟩
  funext k
  change (x i*b j-x j*b i)/D*a k+(a i*x j-a j*x i)/D*b k=x k
  have he := wedgeTwoFive_det_zero h i j k
  unfold detThreeColumns at he
  field_simp [hd]
  dsimp [D]
  linear_combination -he

#print axioms wedgeTwoFive_det_zero
#print axioms wedgeTwoFive_in_decomposable_plane
end M3Native
