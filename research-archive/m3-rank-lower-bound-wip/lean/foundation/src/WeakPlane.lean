import NativeFour
/-! Weak physical plane capacity 9. This deliberately avoids the more
difficult sharp plane capacity 8. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def planeGroup (T : MatrixTape K P Q S I) (H : Submodule K (P → K)) (G : Finset I) : Prop :=
  ∀ i∈G,∀ q,(fun p => T.U i p q)∈H

def planeOutput (a b : P → K) : Matrix S P K →ₗ[K] ((S → K) × (S → K)) :=
  (rightApply a).prod (rightApply b)

theorem alpha_plane_zero (T : MatrixTape K P Q S I) (H : Submodule K (P → K))
    (G : Finset I) (hG : planeGroup T H G)
    (k : P → K) (hk : k∈laneAnnihilator H) (eta : Q → K)
    (i : I) (hi : i∈G) :
    T.alpha (outerColumnLin eta k) i=0 := by
  have hzero : ∀ q,dotProduct k (fun p => T.U i p q)=0 :=
    fun q => (Submodule.mem_dualAnnihilator (dotLin k)).mp hk _ (hG i hi q)
  simp only [MatrixTape.alpha,MatrixTape.rotate,MatrixTape.gamma,outerColumnLin_apply]
  calc
    (∑ q, ∑ p, eta q * k p * T.U i p q) =
        ∑ q, eta q*(dotProduct k (fun p => T.U i p q)) := by
      simp_rw [dotProduct,Finset.mul_sum,mul_assoc]
    _ = 0 := by simp [hzero]

theorem planeOutput_native_zero (a b k : P → K)
    (hka : dotProduct k a=0) (hkb : dotProduct k b=0)
    (eta : Q → K) (B : Matrix S Q K) :
    planeOutput a b (B*outerColumnLin eta k)=0 := by
  apply Prod.ext
  · change (B*outerColumnLin eta k).mulVec a=0
    rw [← Matrix.mulVec_mulVec]
    have he : (outerColumnLin eta k).mulVec a=0 := by
      funext q
      change (∑ p, eta q*k p*a p)=0
      simp_rw [mul_assoc,← Finset.mul_sum]
      change eta q*dotProduct k a=0
      simp [hka]
    rw [he,Matrix.mulVec_zero]
  · change (B*outerColumnLin eta k).mulVec b=0
    rw [← Matrix.mulVec_mulVec]
    have he : (outerColumnLin eta k).mulVec b=0 := by
      funext q
      change (∑ p, eta q*k p*b p)=0
      simp_rw [mul_assoc,← Finset.mul_sum]
      change eta q*dotProduct k b=0
      simp [hkb]
    rw [he,Matrix.mulVec_zero]

/-- Budget via actual independent restricted W pivots. If the physical
plane is annihilated by k, every input B is recoverable from the remaining
literal V coefficients, after deleting the plane group and those pivots. -/
theorem plane_budget [DecidableEq I]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (H : Submodule K (P → K)) (G : Finset I) (hG : planeGroup T H G)
    (a b k : P → K) (ha : a∈H) (hb : b∈H) (hk : k∈laneAnnihilator H) (hk0 : k≠0) :
    Fintype.card S*Fintype.card Q+G.card+
      Module.finrank K (labelSpan (K := K) (fun i => planeOutput a b (T.W i)) (Finset.univ \ G))
        ≤ Fintype.card I := by
  classical
  let J0 := Finset.univ \ G
  let D := labelSpan (K := K) (fun i => planeOutput a b (T.W i)) J0
  obtain ⟨J,hJ,hli,hcard⟩ := finset_span_basis (K := K) J0 (fun i => planeOutput a b (T.W i))
  let R := J0 \ J
  let f := betaRestrict T R
  have hka := (Submodule.mem_dualAnnihilator (dotLin k)).mp hk a ha
  have hkb := (Submodule.mem_dualAnnihilator (dotLin k)).mp hk b hb
  have hker : f.ker=⊥ := by
    apply le_antisymm _ bot_le
    intro B hB
    have hβ := LinearMap.mem_ker.mp hB
    have hzero (eta : Q→K) : B*outerColumnLin eta k=0 := by
      let A := outerColumnLin eta k
      have hsum : (∑ i∈J,(T.alpha A i*T.beta B i) • T.W i)=B*A := by
        rw [← h.mul_eq A B]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i hi hnot
        by_cases hiG : i∈G
        · have he := alpha_plane_zero T H G hG k hk eta i hiG
          change T.alpha A i=0 at he
          simp [he]
        · have hiR : i∈R := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hi,hiG⟩,hnot⟩
          have he : T.beta B i=0 := congrFun hβ ⟨i,hiR⟩
          simp [he]
      have hh := congrArg (planeOutput a b) hsum
      rw [planeOutput_native_zero a b k hka hkb eta B,map_sum] at hh
      simp_rw [map_smul] at hh
      have hzero' : (∑ i : {i // i∈J},(T.alpha A i*T.beta B i) • planeOutput a b (T.W i))=0 :=
        (Finset.sum_subtype J (fun _ => Iff.rfl)
          (fun i : I => (T.alpha A i*T.beta B i) • planeOutput a b (T.W i))).symm.trans hh
      have hc := Fintype.linearIndependent_iff.mp hli _ hzero'
      rw [← hsum]
      exact Finset.sum_eq_zero (fun i hi => by rw [hc ⟨i,hi⟩,zero_smul])
    obtain ⟨p,hp⟩ := M3Pointcap.exists_nonzero_coord hk0
    change B=0
    ext s q
    have hh := congrFun (congrFun (hzero (Pi.single q (1 : K))) s) p
    change (∑ j,B s j*((Pi.single q (1 : K) : Q→K) j*k p))=0 at hh
    simp only [Pi.single_apply,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hh
    simp at hh
    exact hh.resolve_right hp
  have hf : Function.Injective f := LinearMap.ker_eq_bot.mp hker
  have hdim := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_matrix,Module.finrank_self,mul_one,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hdim
  have hJc : J.card≤J0.card := Finset.card_le_card hJ
  have hGc := Finset.card_le_univ G
  have hR : R.card=J0.card-J.card := by rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hJ]
  have h0 : J0.card=Fintype.card I-G.card := by simp [J0,Finset.card_sdiff]
  change J.card=Module.finrank K D at hcard
  change Fintype.card S*Fintype.card Q+G.card+Module.finrank K D≤Fintype.card I
  omega


theorem gamma_outer_dots (T : MatrixTape K P Q S I) (a : P→K) (r : S→K) (i : I) :
    T.gamma (Matrix.vecMulVec a r) i=dotProduct r ((T.W i).mulVec a) := by
  simp only [MatrixTape.gamma,Matrix.vecMulVec_apply,dotProduct,Matrix.mulVec]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  congr 1
  funext s
  congr 1
  funext p
  ring

theorem skewLin_surjective :
    Function.Surjective (skewLin : ((S→K)×(S→K)) →ₗ[K] Module.Dual K ((S→K)×(S→K))) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp skewLin_injective

def planeAnnihilator (D : Submodule K ((S→K)×(S→K))) :
    Submodule K ((S→K)×(S→K)) := D.dualAnnihilator.comap skewLin

theorem planeAnnihilator_finrank (D : Submodule K ((S→K)×(S→K))) :
    Module.finrank K (planeAnnihilator D)+Module.finrank K D=2*Fintype.card S := by
  have he := (Submodule.equivMapOfInjective _ skewLin_injective (planeAnnihilator D)).finrank_eq
  have hm : (planeAnnihilator D).map skewLin=D.dualAnnihilator :=
    Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr skewLin_surjective]; exact le_top)
  rw [hm] at he
  have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq D
  rw [Module.finrank_prod,Module.finrank_fintype_fun_eq_card] at hh
  omega

theorem skew_test_gamma (T : MatrixTape K P Q S I) (a b : P→K)
    (v : (S→K)×(S→K)) (i : I) :
    T.gamma (pairEmbed b (-a) v) i = skewPair v (planeOutput a b (T.W i)) := by
  change T.gammaLin (Matrix.vecMulVec b v.1+Matrix.vecMulVec (-a) v.2) i=_
  rw [map_add]
  change T.gamma (Matrix.vecMulVec b v.1) i+T.gamma (Matrix.vecMulVec (-a) v.2) i=_
  rw [gamma_outer_dots,gamma_outer_dots,Matrix.mulVec_neg,dotProduct_neg]
  change _=dotProduct v.1 ((T.W i).mulVec b)-dotProduct v.2 ((T.W i).mulVec a)
  rw [sub_eq_add_neg]

theorem plane_test_supported [DecidableEq I]
    (T : MatrixTape K P Q S I) (G : Finset I) (a b : P→K) :
    supported T G ((planeAnnihilator (labelSpan (K := K) (fun i => planeOutput a b (T.W i))
      (Finset.univ \ G))).map (pairEmbed b (-a))) := by
  intro C hC i hi
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hC
  rw [skew_test_gamma]
  have hm : planeOutput a b (T.W i)∈labelSpan (K := K)
      (fun i => planeOutput a b (T.W i)) (Finset.univ \ G) :=
    Submodule.subset_span ⟨⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hi⟩⟩,rfl⟩
  exact (Submodule.mem_dualAnnihilator (skewLin v)).mp hv _ hm

/-- Exact weak physical plane capacity nine, from the native test f+7
lower bound and direct projected-W budget. No sharp pointcap premise. -/
theorem weak_plane9 [Nonempty Q]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (hr : Fintype.card I≤21) (H : Submodule K (P→K)) (hH : Module.finrank K H=2)
    (G : Finset I) (hG : planeGroup T H G) : G.card≤9 := by
  classical
  have hHn : H≠⊥ := by intro he; rw [he,finrank_bot] at hH; omega
  obtain ⟨b,hb,hb0⟩ := (Submodule.ne_bot_iff _).mp hHn
  obtain ⟨a,ha,hli,_⟩ := pair_basis_of_nonzero H hH b hb hb0
  obtain ⟨ap,bp,hpa,hpb,hqa,hqb⟩ := dual_pair a b hli
  have hkdim := laneAnnihilator_finrank H
  rw [hp,hH] at hkdim
  have hKn : laneAnnihilator H≠⊥ := by
    intro he
    rw [he,finrank_bot] at hkdim
    omega
  obtain ⟨k,hk,hk0⟩ := (Submodule.ne_bot_iff _).mp hKn
  let D := labelSpan (K := K) (fun i => planeOutput a b (T.W i)) (Finset.univ \ G)
  let E := (planeAnnihilator D).map (pairEmbed b (-a))
  have hbudget := plane_budget h H G hG a b k ha hb hk hk0
  rw [hq,hs] at hbudget
  change 3*3+G.card+Module.finrank K D≤Fintype.card I at hbudget
  have hdim := planeAnnihilator_finrank D
  rw [hs] at hdim
  have h1 : dotProduct bp (-a)=0 := by simp [dotProduct_neg,hqa]
  have h2 : dotProduct (-ap) b=0 := by simp [neg_dotProduct,hpb]
  have h3 : dotProduct (-ap) (-a)=1 := by simp [neg_dotProduct,dotProduct_neg,hpa]
  have hi := pairEmbed_injective (Q := S) b (-a) bp (-ap) hqb h1 h2 h3
  have hE := (Submodule.equivMapOfInjective _ hi (planeAnnihilator D)).finrank_eq
  change Module.finrank K (planeAnnihilator D)=Module.finrank K E at hE
  have hEs : supported T G E := plane_test_supported T G a b
  by_contra hn
  have h4 : 4≤Module.finrank K E := by omega
  have hbound := native_f_ge_four h hp hq hs G E hEs h4
  omega

#print axioms plane_budget
#print axioms planeAnnihilator_finrank
#print axioms plane_test_supported
#print axioms weak_plane9
end M3Native
