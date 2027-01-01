import SecondSymmetrizerBridge
import ExceptionalDirection
/-! Remove the arbitrary coordinate-basis choices in the literal block
argument. The only remaining assumptions are geometric (concise,
invertible symmetrizer), normalized zero-free, and native response cap. -/
open scoped BigOperators
namespace M3Foundation
open M3Conductor
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem exists_basisPair_of_finrank_two (hV : Module.finrank K V=2) :
    ∃ z0 z1 : V, (∀ z : V, ∃ a b : K,z=a•z0+b•z1) ∧
      (∀ a b : K,(a≠0∨b≠0)→a•z0+b•z1≠0) := by
  classical
  let e := Module.finBasisOfFinrankEq K V hV
  refine ⟨e 0,e 1,?_,?_⟩
  · intro z
    refine ⟨e.repr z 0,e.repr z 1,?_⟩
    have he := e.sum_repr z
    rw [Fin.sum_univ_two] at he
    exact he.symm
  · intro a b hab he
    have h0 := congrArg (fun z=>e.repr z 0) he
    have h1 := congrArg (fun z=>e.repr z 1) he
    simp at h0 h1
    rcases hab with ha|hb
    · exact ha h0
    · exact hb h1

theorem exists_basisTriple_extending (hV : Module.finrank K V=3) (eta : V) (heta : eta≠0) :
    ∃ theta0 theta1 : V, ∀ x : V, ∃ a b c : K,x=a•eta+b•theta0+c•theta1 := by
  classical
  let L : Submodule K V := K∙eta
  have hL : Module.finrank K L=1 := finrank_span_singleton heta
  have hp : L≠⊤ := by intro he; rw [he,finrank_top,hV] at hL; omega
  obtain ⟨theta0,h0⟩ : ∃ t : V,t∉L := by
    by_contra! hbad
    exact hp (eq_top_iff.mpr (fun x _=>hbad x))
  let M := L⊔K∙theta0
  have hM : Module.finrank K M=2 := by
    change Module.finrank K (L⊔K∙theta0 : Submodule K V)=2
    rw [Submodule.finrank_sup_span_singleton h0,hL]
  have hMp : M≠⊤ := by intro he; rw [he,finrank_top,hV] at hM; omega
  obtain ⟨theta1,h1⟩ : ∃ t : V,t∉M := by
    by_contra! hbad
    exact hMp (eq_top_iff.mpr (fun x _=>hbad x))
  have htop : M⊔K∙theta1=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Submodule.finrank_sup_span_singleton h1,hM,hV]
  refine ⟨theta0,theta1,fun x=>?_⟩
  have hx : x∈M⊔K∙theta1 := by rw [htop]; exact Submodule.mem_top
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  change y∈L⊔K∙theta0 at hy
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨a,b,c,rfl⟩

variable {P Q S I : Type*} [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Nonempty P]

theorem MatrixTape.BrentExact.secondProduct_le_four_of_t_two_invertible_symmetrizer
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q→K) (heta : eta≠0)
    (hP : Fintype.card P=3) (hQ : Fintype.card Q=3)
    (ht : Module.finrank K (T.secondZ eta)=2)
    (h1 : 1 ∈ T.maskSpace eta)
    (hnz : ∀ u : P → K, u ≠ 0 → ∀ B : Matrix S Q K,
      (∀ i, T.maskLin eta u i * T.beta B i = 0) → B = 0)
    (hl : Module.finrank K (h.secondResponseSpace eta)≤5)
    (d : I→K) (C : (P→K)→Matrix P S K)
    (hC : ∀ u i, T.gamma (C u) i=T.maskLin eta u i*d i)
    (hCi : Function.Injective C)
    (e : (P→K) ≃ₗ[K] (S→K))
    (he : IsSymmetrizer (conductorCubic C) e.toLinearMap) :
    Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))≤4 := by
  obtain ⟨z0,z1,hZ,hZi⟩ := exists_basisPair_of_finrank_two ht
  have hdQ : Module.finrank K (Q→K)=3 := by rwa [Module.finrank_fintype_fun_eq_card]
  obtain ⟨theta0,theta1,hTheta⟩ := exists_basisTriple_extending hdQ eta heta
  exact h.secondProduct_le_four_of_invertible_symmetrizer eta theta0 theta1 heta hP z0 z1
    hZ hZi hTheta h1 hnz hl d C hC hCi e he

#print axioms exists_basisPair_of_finrank_two
#print axioms exists_basisTriple_extending
#print axioms MatrixTape.BrentExact.secondProduct_le_four_of_t_two_invertible_symmetrizer
end M3Foundation
