import NativeFourProportional
import ExactPlaneEight
import TapeOperations
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.FieldTheory.IsAlgClosed.Basic
import CapacityIntegration
import LiteralFiveCapacity

/- BEGIN ORIGINAL NativeDoublePlaneNear -/

/-! Native low physical aggregates cannot be computed near minimal
length on an exact 21-tape. Delete just one outside held U factor,
preserving every original V factor; minimum native support then
forces nine or eleven untouched V labels into their physical plane,
contrary to sharp plane8. This avoids a two-sided coloop argument. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem native_double_plane_support_three_far
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (G:Finset I) (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hE:supported T G E) (h3:Module.finrank K E=3)
    (p r:Fin 3→K) (hp:p≠0) (hr:r≠0)
    (hcol:∀ C∈E,leftApply p C=0) (hrow:∀ C∈E,leftApply r C.transpose=0) :
    11≤G.card := by
  classical
  by_contra! h10
  have h9 := native_three h (by simp) (by simp) G E hE h3
  norm_num at h9
  let H := (dotLin p).ker
  let R := (dotLin r).ker
  have hpdim : Module.finrank K H=2 := by
    have hh := nonzeroForm_ker_finrank (dotLin p)
      (fun he=>hp (dotLin_injective (by simpa using he)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change Module.finrank K H+1=3 at hh
    omega
  have hrdim : Module.finrank K R=2 := by
    have hh := nonzeroForm_ker_finrank (dotLin r)
      (fun he=>hr (dotLin_injective (by simpa using he)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change Module.finrank K R+1=3 at hh
    omega
  have hex : ∃ i∈G,leftApply p (T.U i)≠0 := by
    by_contra! hn
    have hcap := exact_plane_capacity8 h hI H hpdim G (by
      intro i hi q
      apply LinearMap.mem_ker.mpr
      simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin] using congrFun (hn i hi) q)
    omega
  obtain ⟨i,hi,hu⟩ := hex
  obtain ⟨j,hj⟩ := M3Pointcap.exists_nonzero_coord hu
  let L : (Fin 3→K)→ₗ[K] Matrix (Fin 3) (Fin 3) K :=
    { toFun v := (v j / leftApply p (T.U i) j) • T.U i
      map_add' v w := by simp only [Pi.add_apply,add_div,add_smul]
      map_smul' c v := by simp only [Pi.smul_apply,smul_eq_mul,mul_div_assoc,smul_smul,RingHom.id_apply] }
  have hkill : L (leftApply p (T.U i))=T.U i := by
    change (leftApply p (T.U i) j / leftApply p (T.U i) j) • T.U i=_
    rw [div_self hj,one_smul]
  obtain ⟨T',hT',hE',hV⟩ := graphWDeletion_native_test h.rotate p L G {i} E hE hcol (by
    intro k hk
    have he:k=i := Finset.mem_singleton.mp hk
    subst k
    exact hkill)
  let G' := (G\{i}).map (Function.Embedding.inl : I↪Sum I (Fin 3×Fin 3))
  have hG' : G'.card=G.card-1 := by simp [G',Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hi)]
  have h9' := native_three hT'.rotate.rotate (by simp) (by simp) G' E hE' h3
  norm_num at h9'
  have he9 : G'.card=9 := by omega
  let tr := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  let E' := E.map tr
  let T'' := T'.rotate.rotate.reverse.rotate
  have he3 := (Submodule.equivMapOfInjective tr (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective E).finrank_eq
  change Module.finrank K E=Module.finrank K E' at he3
  have hE'3 : Module.finrank K E'=3 := by omega
  have hE'' : supported T'' G' E' := by
    rintro C ⟨B,hB,rfl⟩ j hj
    change T'.rotate.rotate.reverse.rotate.gamma B.transpose j=0
    rw [transpose_gamma]
    exact hE' B hB j hj
  have htest : ∀ C∈E',leftApply r C=0 := by
    rintro C ⟨B,hB,rfl⟩
    exact hrow B hB
  have hAnn := native_nine_U_annihilator hT'.rotate.rotate.reverse.rotate (by simp) (by simp) (by simp)
    G' he9 E' hE'' hE'3 r htest
  have hold : ∀ j∈G\{i},(T.V j).transpose∈columnBank R := by
    intro j hj l
    have hh := hAnn (Sum.inl j) (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
    change leftApply r ((T'.U (Sum.inl j)).transpose)=0 at hh
    rw [hV j] at hh
    apply LinearMap.mem_ker.mpr
    simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin,MatrixTape.rotate] using congrFun hh l
  have hc := exact_plane_capacity8 h.reverse.rotate hI R hrdim (G\{i}) hold
  have hh : (G\{i}).card=9 := by simpa [G'] using he9
  omega

#print axioms native_double_plane_support_three_far
end M3NoConic
/- END ORIGINAL NativeDoublePlaneNear -/
/- BEGIN ORIGINAL NativeFourPlaneNear -/

/-! Native four-dimensional test family constrained to a physical
column plane needs at least thirteen labels in an exact 21-tape.
Project one outside held U factor. The remaining ≤11 labels are
either forbidden by the strict full-aggregate native f4 theorem or
are native-minimal and force all untouched V labels into a plane. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem native_four_column_plane_support_far
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (G:Finset I) (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hE:supported T G E) (h4:Module.finrank K E=4)
    (p:Fin 3→K) (hp:p≠0) (hcol:∀ C∈E,leftApply p C=0) :
    13≤G.card := by
  classical
  by_contra! h12
  have h11:=native_four h (by simp) (by simp) (by simp) G E hE h4
  let H:=(dotLin p).ker
  have hpdim : Module.finrank K H=2 := by
    have hh := nonzeroForm_ker_finrank (dotLin p)
      (fun he=>hp (dotLin_injective (by simpa using he)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change Module.finrank K H+1=3 at hh
    omega
  have hex : ∃ i∈G,leftApply p (T.U i)≠0 := by
    by_contra! hn
    have hcap := exact_plane_capacity8 h hI H hpdim G (by
      intro i hi q
      apply LinearMap.mem_ker.mpr
      simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin] using congrFun (hn i hi) q)
    omega
  obtain ⟨i,hi,hu⟩ := hex
  obtain ⟨j,hj⟩ := M3Pointcap.exists_nonzero_coord hu
  let L : (Fin 3→K)→ₗ[K] Matrix (Fin 3) (Fin 3) K :=
    { toFun v := (v j / leftApply p (T.U i) j) • T.U i
      map_add' v w := by simp only [Pi.add_apply,add_div,add_smul]
      map_smul' c v := by simp only [Pi.smul_apply,smul_eq_mul,mul_div_assoc,smul_smul,RingHom.id_apply] }
  have hkill : L (leftApply p (T.U i))=T.U i := by
    change (leftApply p (T.U i) j / leftApply p (T.U i) j) • T.U i=_
    rw [div_self hj,one_smul]
  obtain ⟨T',hT',hE',hV⟩ := graphWDeletion_native_test h.rotate p L G {i} E hE hcol (by
    intro k hk
    have he:k=i := Finset.mem_singleton.mp hk
    subst k
    exact hkill)
  let G' := (G\{i}).map (Function.Embedding.inl : I↪Sum I (Fin 3×Fin 3))
  have hG' : G'.card=G.card-1 := by simp [G',Finset.card_sdiff,Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hi)]
  have he11' := native_four hT'.rotate.rotate (by simp) (by simp) (by simp) G' E hE' h4
  have he11 : G'.card=11 := by omega
  let tr := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  let E' := E.map tr
  let T'' := T'.rotate.rotate.reverse.rotate
  have he4 := (Submodule.equivMapOfInjective tr (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective E).finrank_eq
  change Module.finrank K E=Module.finrank K E' at he4
  have hE'4 : Module.finrank K E'=4 := by omega
  have hE'' : supported T'' G' E' := by
    rintro C ⟨B,hB,rfl⟩ j hj
    change T'.rotate.rotate.reverse.rotate.gamma B.transpose j=0
    rw [transpose_gamma]
    exact hE' B hB j hj
  have hcolmax := Submodule.finrank_le (colAggregate E')
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hcolmax
  have hcol2 : Module.finrank K (colAggregate E')≤2 := by
    by_contra! hn
    have he3:Module.finrank K (colAggregate E')=3 := by omega
    have hh:=native_four_strict_colaggregate hT'.rotate.rotate.reverse.rotate (by simp) (by simp) (by simp)
      G' E' hE'' hE'4 he3
    omega
  have hlt : colAggregate E'<⊤ := lt_of_le_of_ne le_top (fun he=>by
    rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hcol2; omega)
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_lt hlt
  obtain ⟨l,hl,hHl⟩ := Submodule.exists_le_ker_of_notMem hv
  obtain ⟨r,hr⟩ := dotLin_surjective l
  have hr0:r≠0 := by intro hz; exact hl (by rw [← hr,hz]; simp [dotLin])
  let R := (dotLin r).ker
  have hrdim : Module.finrank K R=2 := by
    have hh := nonzeroForm_ker_finrank (dotLin r)
      (fun he=>hr0 (dotLin_injective (by simpa using he)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change Module.finrank K R+1=3 at hh
    omega
  have htest : ∀ C∈E',leftApply r C=0 := by
    intro C hC
    funext j
    have hh:(fun k=>C k j)∈colAggregate E' := (test_le_doubleBank E' hC).1 j
    have he := LinearMap.mem_ker.mp (hHl hh)
    rw [← hr] at he
    simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin] using he
  have hAnn := native_four_U_annihilator hT'.rotate.rotate.reverse.rotate (by simp) (by simp) (by simp)
    G' he11 E' hE'' hE'4 r htest
  have hold : ∀ j∈G\{i},(T.V j).transpose∈columnBank R := by
    intro j hj l
    have hh := hAnn (Sum.inl j) (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
    change leftApply r ((T'.U (Sum.inl j)).transpose)=0 at hh
    rw [hV j] at hh
    apply LinearMap.mem_ker.mpr
    simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin,MatrixTape.rotate] using congrFun hh l
  have hc := exact_plane_capacity8 h.reverse.rotate hI R hrdim (G\{i}) hold
  have hh : (G\{i}).card=11 := by simpa [G'] using he11
  omega

#print axioms native_four_column_plane_support_far
end M3NoConic
/- END ORIGINAL NativeFourPlaneNear -/
/- BEGIN ORIGINAL GeneralGraphProjection -/

/-! Any linear projection of a held U bank that fixes every native
slice on a test subspace can be completed to a full exact tape.
Correction terms have coefficient forms vanishing on that subspace.
This makes multi-pivot native graph deletion valid without assuming
the restricted tensor is a full matrix multiplication tape. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K P Q S I:Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [DecidableEq P] [DecidableEq Q] [DecidableEq S] [DecidableEq I]

theorem brentExact_of_CB
    (T:MatrixTape K P Q S I)
    (h:∀ (C:Matrix P S K) (B:Matrix S Q K),
      (∑ i,(T.beta B i*T.gamma C i) • T.U i)=C*B) :
    T.BrentExact := by
  classical
  intro p q q' s s' p'
  let C := Matrix.vecMulVec (Pi.single p' (1:K)) (Pi.single s' 1)
  let B := Matrix.vecMulVec (Pi.single s (1:K)) (Pi.single q' 1)
  have he := congrFun (congrFun (h C B) p) q
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at he
  have hγ : ∀ i,T.gamma C i=T.W i s' p' := by
    intro i
    change T.gamma (Matrix.vecMulVec (Pi.single p' (1:K)) (Pi.single s' 1)) i=_
    rw [gamma_outer_wRow]
    simp [wRow,Matrix.vecMul,dotProduct,Pi.single_apply]
  have hβ : ∀ i,T.beta B i=T.V i q' s := by
    intro i
    change T.beta (Matrix.vecMulVec (Pi.single s (1:K)) (Pi.single q' 1)) i=_
    rw [beta_outer_single]
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  have hCB:C*B=(if s'=s then (1:K) else 0) •
      Matrix.vecMulVec (Pi.single p' 1) (Pi.single q' 1) := by
    rw [show C=Matrix.vecMulVec (Pi.single p' (1:K)) (Pi.single s' 1) from rfl,
      show B=Matrix.vecMulVec (Pi.single s (1:K)) (Pi.single q' 1) from rfl,
      Matrix.vecMulVec_mul_vecMulVec]
    by_cases h':s'=s <;> simp [dotProduct,Pi.single_apply,h',zero_smul,eq_comm]
  rw [hCB] at he
  simp_rw [hγ,hβ] at he
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Pi.single_apply] at he
  have hh : (∑ i,(T.V i q' s*T.W i s' p')*T.U i p q)=
      (if s'=s then (1:K) else 0)*((if p=p' then 1 else 0)*(if q=q' then 1 else 0)) := by
    simpa [eq_comm] using he
  calc
    (∑ i,T.U i p q*T.V i q' s*T.W i s' p') =
      ∑ i,(T.V i q' s*T.W i s' p')*T.U i p q := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
    _ = _ := hh
    _ = _ := by by_cases hp:p=p' <;> by_cases hq:q=q' <;> by_cases hs:s=s' <;>
      simp [hp,hq,hs,eq_comm]

/-- Linear projection onto the test quotient, realized in the same
physical matrix space by any chosen complement. -/
theorem exists_test_complement_map (E:Submodule K (Matrix P S K)) :
    ∃ π:Matrix P S K→ₗ[K] Matrix P S K,(∀ C∈E,π C=0) ∧ ∀ C,C-π C∈E := by
  classical
  obtain ⟨H,hH⟩ := Submodule.exists_isCompl E
  let f := E.subtype.comp (E.projectionOnto H hH)
  let π := LinearMap.id-f
  refine ⟨π,?_,?_⟩
  · intro C hC
    change C-(E.projectionOnto H hH C).val=0
    rw [Submodule.projectionOnto_apply_of_mem_left hH hC]
    exact sub_self _
  · intro C
    change C-(C-(E.projectionOnto H hH C).val)∈E
    rw [sub_sub_cancel]
    exact (E.projectionOnto H hH C).property

theorem general_U_graph_extension
    {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (E:Submodule K (Matrix P S K))
    (F:Matrix P Q K→ₗ[K] Matrix P Q K)
    (hfix:∀ C∈E,∀ B:Matrix S Q K,F (C*B)=C*B) :
    ∃ T':MatrixTape K P Q S (Sum I (P×S×Q)), T'.BrentExact ∧
      (∀ i,T'.U (Sum.inl i)=F (T.U i)) ∧
      (∀ i,T'.V (Sum.inl i)=T.V i) ∧
      (∀ i,T'.W (Sum.inl i)=T.W i) ∧
      (∀ C∈E,∀ j,T'.gamma C (Sum.inr j)=0) := by
  classical
  obtain ⟨π,hπzero,hπdiff⟩ := exists_test_complement_map E
  let D : Matrix P Q K→ₗ[K] Matrix P Q K := LinearMap.id-F
  let ℓ : P×S→Module.Dual K (Matrix P S K) := fun j=>
    { toFun C := π C j.1 j.2
      map_add' C C' := by rw [map_add,Matrix.add_apply]
      map_smul' c C := by rw [map_smul,Matrix.smul_apply,RingHom.id_apply] }
  have hw (j:P×S) : ∃ W:Matrix S P K,traceLinearMap W=ℓ j :=
    traceLinearMap_surjective (ℓ j)
  choose W hW using hw
  let T' : MatrixTape K P Q S (Sum I (P×S×Q)) :=
    ⟨Sum.elim (fun i=>F (T.U i)) (fun j=>D (Matrix.single j.1 j.2.2 1)),
     Sum.elim T.V (fun j=>Matrix.single j.2.2 j.2.1 1),
     Sum.elim T.W (fun j=>W (j.1,j.2.1))⟩
  have hγ (C:Matrix P S K) (j:P×S×Q) : T'.gamma C (Sum.inr j)=π C j.1 j.2.1 := by
    change tracePairLin C (W (j.1,j.2.1))=π C j.1 j.2.1
    have hh:=LinearMap.congr_fun (hW (j.1,j.2.1)) C
    change (∑ s,∑ p,W (j.1,j.2.1) s p*C p s)=π C j.1 j.2.1 at hh
    change (∑ p,∑ s,C p s*W (j.1,j.2.1) s p)=_
    rw [Finset.sum_comm]
    simpa [mul_comm] using hh
  have hβ (B:Matrix S Q K) (j:P×S×Q) : T'.beta B (Sum.inr j)=B j.2.1 j.2.2 := by
    change ∑ s,∑ q,B s q*(Matrix.single j.2.2 j.2.1 (1:K)) q s=_
    simp [Matrix.single_apply,ite_and,eq_comm]
  have hnew (C:Matrix P S K) (B:Matrix S Q K) :
      (∑ j:P×S×Q,(B j.2.1 j.2.2*π C j.1 j.2.1) • D (Matrix.single j.1 j.2.2 1))=
      D ((π C)*B) := by
    simp_rw [← map_smul]
    rw [← map_sum]
    congr 1
    ext p q
    rw [Fintype.sum_prod_type,Matrix.sum_apply,Matrix.mul_apply]
    simp_rw [Fintype.sum_prod_type,Matrix.sum_apply,Matrix.smul_apply,Matrix.single_apply,smul_eq_mul]
    simp [ite_and,eq_comm,mul_comm]
  have hCB : ∀ C B,(∑ i,(T'.beta B i*T'.gamma C i) • T'.U i)=C*B := by
    intro C B
    rw [Fintype.sum_sum_type]
    change (∑ i,(T.beta B i*T.gamma C i) • F (T.U i))+
      (∑ j:P×S×Q,(T'.beta B (Sum.inr j)*T'.gamma C (Sum.inr j)) • D (Matrix.single j.1 j.2.2 1))=_
    simp_rw [hγ,hβ]
    rw [hnew]
    simp_rw [← map_smul]
    rw [← map_sum,h.mul_cycleCB]
    have hdiff : D ((C-π C)*B)=0 := by
      change (C-π C)*B-F ((C-π C)*B)=0
      rw [hfix (C-π C) (hπdiff C) B,sub_self]
    have hsplit:C*B=(C-π C)*B+(π C)*B := by rw [Matrix.sub_mul]; abel
    have hd : D (C*B)=D ((π C)*B) := by rw [hsplit,map_add,hdiff,zero_add]
    rw [← hd]
    change F (C*B)+(C*B-F (C*B))=C*B
    abel
  refine ⟨T',brentExact_of_CB T' hCB,fun i=>rfl,fun i=>rfl,fun i=>rfl,?_⟩
  intro C hC j
  rw [hγ,hπzero C hC]
  rfl

def zeroWOnGeneral (T:MatrixTape K P Q S I) (Z:Finset I) : MatrixTape K P Q S I :=
  ⟨T.U,T.V,fun i=>if i∈Z then 0 else T.W i⟩

theorem zeroWOnGeneral_exact {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (Z:Finset I) (hz:∀ i∈Z,T.U i=0) :
    (zeroWOnGeneral T Z).BrentExact := by
  intro p q q' s s' p'
  have he := h p q q' s s' p'
  rw [← he]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hmem:i∈Z
  · simp [zeroWOnGeneral,hmem,hz i hmem]
  · simp [zeroWOnGeneral,hmem]

theorem general_U_graph_deletion
    {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (E:Submodule K (Matrix P S K)) (G Z:Finset I) (hE:supported T G E)
    (F:Matrix P Q K→ₗ[K] Matrix P Q K)
    (hfix:∀ C∈E,∀ B:Matrix S Q K,F (C*B)=C*B)
    (hkill:∀ i∈Z,F (T.U i)=0) :
    ∃ T':MatrixTape K P Q S (Sum I (P×S×Q)),T'.BrentExact ∧
      supported T' ((G\Z).map Function.Embedding.inl) E ∧
      ∀ i∉Z,T'.V (Sum.inl i)=T.V i := by
  classical
  obtain ⟨T₁,hT₁,hU,hV,hW,hγ⟩ := general_U_graph_extension h E F hfix
  let Z' := Z.map (Function.Embedding.inl : I↪Sum I (P×S×Q))
  let T' := zeroWOnGeneral T₁ Z'
  have hz : ∀ i∈Z',T₁.U i=0 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    change T₁.U (Sum.inl j)=0
    rw [hU,hkill j hj]
  have hT' : T'.BrentExact := zeroWOnGeneral_exact hT₁ Z' hz
  refine ⟨T',hT',?_,?_⟩
  · intro C hC i hi
    cases i with
    | inl j =>
      by_cases hj:j∈Z
      · simp [T',zeroWOnGeneral,Z',hj,MatrixTape.gamma]
      · have hjG:j∉G := fun hh=>hi (Finset.mem_map.mpr ⟨j,Finset.mem_sdiff.mpr ⟨hh,hj⟩,rfl⟩)
        change tracePairLin C (T'.W (Sum.inl j))=0
        have hW' : T'.W (Sum.inl j)=T.W j := by simp [T',zeroWOnGeneral,Z',hj,hW]
        rw [hW']
        exact hE C hC j hjG
    | inr j =>
      have hW':T'.W (Sum.inr j)=T₁.W (Sum.inr j) := by simp [T',zeroWOnGeneral,Z']
      change tracePairLin C (T'.W (Sum.inr j))=0
      rw [hW']
      exact hγ C hC j
  · intro i hi
    exact hV i

#print axioms brentExact_of_CB
#print axioms exists_test_complement_map
#print axioms general_U_graph_extension
#print axioms general_U_graph_deletion
end M3NoConic
/- END ORIGINAL GeneralGraphProjection -/
/- BEGIN ORIGINAL LiteralBasis -/

/-! Literal basis extraction, exact graph deletion of independent
projected factors, and the no-coloop guard for an irrelevant native
projection on a generically supported slice. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K I V:Type*} [Field K] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem literal_basis_subset (u:I→V) (G:Finset I) :
    ∃ D⊆G,LinearIndependent K (fun i:{i//i∈D}=>u i.val) ∧ labelSpan (K:=K) u D=labelSpan (K:=K) u G := by
  classical
  obtain ⟨B,hBG,_,hspan,hli⟩ := exists_linearIndepOn_extension (v:=u)
    (s:=∅) (t:=(G:Set I)) (linearIndepOn_empty K u) (Set.empty_subset _)
  let D:=B.toFinset
  have hD : D⊆G := fun i hi=>hBG (Set.mem_toFinset.mp hi)
  have he : (D:Set I)=B := Set.coe_toFinset B
  have hli' : LinearIndependent K (fun i:{i//i∈D}=>u i.val) := by
    change LinearIndepOn K u (D:Set I)
    rwa [he]
  refine ⟨D,hD,hli',?_⟩
  have hd : Set.range (fun i:{i//i∈D}=>u i.val)=u '' (D:Set I) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  have hg : Set.range (fun i:{i//i∈G}=>u i.val)=u '' (G:Set I) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  unfold labelSpan
  rw [hd,hg,he]
  exact le_antisymm (Submodule.span_mono (Set.image_mono hBG)) (Submodule.span_le.mpr hspan)

theorem graph_delete_projected_basis
    {P Q S:Type*} [Fintype P] [Fintype Q] [Fintype S]
    [DecidableEq P] [DecidableEq Q] [DecidableEq S]
    {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (E:Submodule K (Matrix P S K)) (G D:Finset I) (hE:supported T G E)
    (π:Matrix P Q K→ₗ[K] V)
    (hfix:∀ C∈E,∀ B:Matrix S Q K,π (C*B)=0)
    (hli:LinearIndependent K (fun i:{i//i∈D}=>π (T.U i.val))) :
    ∃ T':MatrixTape K P Q S (Sum I (P×S×Q)),T'.BrentExact ∧
      supported T' ((G\D).map Function.Embedding.inl) E ∧
      ∀ i∉D,T'.V (Sum.inl i)=T.V i := by
  obtain ⟨L,hL⟩ := linear_interpolate hli (fun i:{i//i∈D}=>T.U i.val)
  let F : Matrix P Q K→ₗ[K] Matrix P Q K := LinearMap.id-L.comp π
  have hF : ∀ C∈E,∀ B:Matrix S Q K,F (C*B)=C*B := by
    intro C hC B
    change C*B-L (π (C*B))=C*B
    rw [hfix C hC B,map_zero,sub_zero]
  have hkill : ∀ i∈D,F (T.U i)=0 := by
    intro i hi
    change T.U i-L (π (T.U i))=0
    rw [hL ⟨i,hi⟩,sub_self]
  exact general_U_graph_deletion h E G D hE F hF hkill

theorem irrelevant_projection_no_coloop
    {P Q S:Type*} [Fintype P] [Fintype Q] [Fintype S]
    [DecidableEq P] [DecidableEq Q] [DecidableEq S]
    {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (C:Matrix P S K) (G:Finset I) (hγ:∀ i∈G,T.gamma C i≠0)
    (hγ0:∀ i∉G,T.gamma C i=0)
    (hV:∀ i∈G,T.V i≠0) (π:Matrix P Q K→ₗ[K] V)
    (hfix:∀ B:Matrix S Q K,π (C*B)=0)
    (i:I) (hi:i∈G) :
    π (T.U i)∈labelSpan (K:=K) (fun j=>π (T.U j)) (G.erase i) := by
  classical
  by_contra hn
  obtain ⟨f,hfn,hf⟩ := Submodule.exists_le_ker_of_notMem hn
  have hfi : f (π (T.U i))≠0 := hfn
  have hfother : ∀ j∈G,j≠i→f (π (T.U j))=0 := by
    intro j hj hji
    apply LinearMap.mem_ker.mp
    apply hf
    exact Submodule.subset_span ⟨⟨j,Finset.mem_erase.mpr ⟨hji,hj⟩⟩,rfl⟩
  have hβ : ∀ B:Matrix S Q K,T.beta B i=0 := by
    intro B
    have hh := congrArg (f.comp π) (h.mul_cycleCB C B)
    rw [map_sum] at hh
    simp_rw [map_smul] at hh
    change (∑ j,(T.beta B j*T.gamma C j) • f (π (T.U j)))=f (π (C*B)) at hh
    rw [hfix B,map_zero,Finset.sum_eq_single i] at hh
    · have hzero := (mul_eq_zero.mp hh).resolve_right hfi
      exact (mul_eq_zero.mp hzero).resolve_right (hγ i hi)
    · intro j hj hji
      by_cases hjG:j∈G
      · rw [hfother j hjG hji,smul_zero]
      · rw [hγ0 j hjG,mul_zero,zero_smul]
    · simp
  apply hV i hi
  ext q s
  have hh := hβ (Matrix.vecMulVec (Pi.single s (1:K)) (Pi.single q 1))
  rw [beta_outer_single,Matrix.mulVec_single_one] at hh
  exact hh

#print axioms literal_basis_subset
#print axioms graph_delete_projected_basis
#print axioms irrelevant_projection_no_coloop
end M3NoConic
/- END ORIGINAL LiteralBasis -/
/- BEGIN ORIGINAL NativeTwoPivotNear -/

/-! A low-aggregate three/four-dimensional family on a 21 tape with
two independent held factors outside its physical native column plane
needs at least 12/14 labels. Cut the whole projection basis, and use
native equality on the untouched opposite bank. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem native_double_plane_support_two_pivots_far
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (G:Finset I) (E:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hE:supported T G E)
    (hd:Module.finrank K E=3 ∨ Module.finrank K E=4)
    (hcard:G.card≤(if Module.finrank K E=3 then 11 else 13))
    (p r:Fin 3→K) (hp:p≠0) (hr:r≠0)
    (hcol:∀ C∈E,leftApply p C=0) (hrow:∀ C∈E,leftApply r C.transpose=0)
    (hquot:2≤Module.finrank K (labelSpan (K:=K) (fun i=>leftApply p (T.U i)) G)) :
    False := by
  classical
  obtain ⟨D,hDG,hli,hspan⟩:=literal_basis_subset (K:=K) (fun i=>leftApply p (T.U i)) G
  have hdD := finrank_span_eq_card hli
  change Module.finrank K (labelSpan (K:=K) (fun i=>leftApply p (T.U i)) D)=Fintype.card {i//i∈D} at hdD
  rw [hspan,Fintype.card_coe] at hdD
  obtain ⟨L,hL⟩:=linear_interpolate hli (fun i:{i//i∈D}=>T.U i.val)
  obtain ⟨T',hT',hE',hV⟩:=graphWDeletion_native_test h.rotate p L G D E hE hcol (by
    intro i hi
    exact hL ⟨i,hi⟩)
  let G' := (G\D).map (Function.Embedding.inl : I↪Sum I (Fin 3×Fin 3))
  have hG':G'.card=G.card-D.card := by
    simp [G',Finset.card_sdiff,Finset.inter_eq_left.mpr hDG]
  let tr := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  let E' := E.map tr
  let T'' := T'.rotate.rotate.reverse.rotate
  have hdim := (Submodule.equivMapOfInjective tr (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective E).finrank_eq
  change Module.finrank K E=Module.finrank K E' at hdim
  have hE'' : supported T'' G' E' := by
    rintro C ⟨B,hB,rfl⟩ j hj
    change T'.rotate.rotate.reverse.rotate.gamma B.transpose j=0
    rw [transpose_gamma]
    exact hE' B hB j hj
  have htest:∀ C∈E',leftApply r C=0 := by
    rintro C ⟨B,hB,rfl⟩
    exact hrow B hB
  have hret:9≤G'.card ∧ ∀ j∈G',leftApply r (T''.U j)=0 := by
    rcases hd with hd3|hd4
    · have hmin:=native_three hT'.rotate.rotate.reverse.rotate (by simp) (by simp) G' E' hE'' (by omega)
      norm_num at hmin
      rw [hd3,if_pos rfl] at hcard
      have hex:G'.card=9 := by omega
      exact ⟨by omega,native_nine_U_annihilator hT'.rotate.rotate.reverse.rotate (by simp) (by simp) (by simp) G' hex E' hE'' (by omega) r htest⟩
    · have hmin:=native_four hT'.rotate.rotate.reverse.rotate (by simp) (by simp) (by simp) G' E' hE'' (by omega)
      rw [hd4,if_neg (by decide: (4:ℕ)≠3)] at hcard
      have hex:G'.card=11 := by omega
      exact ⟨by omega,native_four_U_annihilator hT'.rotate.rotate.reverse.rotate (by simp) (by simp) (by simp) G' hex E' hE'' (by omega) r htest⟩
  let R := (dotLin r).ker
  have hrdim:Module.finrank K R=2 := by
    have hh:=nonzeroForm_ker_finrank (dotLin r) (fun he=>hr (dotLin_injective (by simpa using he)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    change Module.finrank K R+1=3 at hh
    omega
  have hplane:∀ i∈G\D,(T.V i).transpose∈columnBank R := by
    intro i hi l
    have hh:=hret.2 (Sum.inl i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
    change leftApply r ((T'.U (Sum.inl i)).transpose)=0 at hh
    rw [hV i] at hh
    apply LinearMap.mem_ker.mpr
    simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin,MatrixTape.rotate] using congrFun hh l
  have hc:=exact_plane_capacity8 h.reverse.rotate hI R hrdim (G\D) hplane
  have hn:(G\D).card=G'.card := by simp [G']
  omega

#print axioms native_double_plane_support_two_pivots_far
end M3NoConic
/- END ORIGINAL NativeTwoPivotNear -/
/- BEGIN ORIGINAL ExtensionShadow -/

/-! A two-by-three product-shadow lower bound in an arbitrary field
extension of an algebraically closed ground field. If a ratio of two
independent scalars preserved a nonzero finite-dimensional subspace,
a ground-field eigenvalue would force that ratio into the ground
field, a contradiction. This avoids valuation theory. -/
open scoped BigOperators
namespace M3NoConic
variable {K L:Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]

def extScale (y:L) : L→ₗ[K] L where
  toFun x := y*x
  map_add' x z := mul_add _ _ _
  map_smul' c x := by simp [Algebra.smul_def,mul_left_comm]

theorem extScale_injective (y:L) (hy:y≠0) : Function.Injective (extScale (K:=K) y) := by
  intro x z he
  exact mul_left_cancel₀ hy he

theorem finite_stable_ratio_ground
    (X:Submodule K L) [Module.Finite K X] (hX:0<Module.finrank K X)
    (r:L) (hr:∀ x∈X,r*x∈X) :
    ∃ c:K,r=algebraMap K L c := by
  let f : Module.End K X := (extScale (K:=K) r).restrict hr
  have hd : f.charpoly.degree≠0 := by
    intro he
    have hh := f.charpoly_natDegree
    have hzero : f.charpoly.natDegree≤0 :=
      Polynomial.natDegree_le_iff_degree_le.mpr (by rw [he]; exact le_rfl)
    omega
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_root f.charpoly hd
  have he := (Module.End.hasEigenvalue_iff_isRoot_charpoly f c).mpr hc
  obtain ⟨x,hx⟩ := he.exists_hasEigenvector
  obtain ⟨hxe,hxn⟩ := Module.End.hasEigenvector_iff.mp hx
  have hEq := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hxe)
  change r*x.val=c • x.val at hEq
  rw [Algebra.smul_def] at hEq
  have hxn' : x.val≠0 := fun h=>hxn (Subtype.ext h)
  exact ⟨c,mul_right_cancel₀ hxn' hEq⟩

theorem scaled_subspaces_ne
    (X:Submodule K L) [Module.Finite K X] (hX:0<Module.finrank K X)
    (u v:L) (hu:u≠0) (hv:v≠0) (hvu:v∉K∙u) :
    X.map (extScale (K:=K) u)≠X.map (extScale (K:=K) v) := by
  intro he
  have hstable : ∀ x∈X,(v/u)*x∈X := by
    intro x hx
    have hh : v*x∈X.map (extScale (K:=K) v) := ⟨x,hx,rfl⟩
    rw [← he] at hh
    obtain ⟨z,hz,hze⟩ := hh
    change u*z=v*x at hze
    have hz' : z=(v/u)*x := by
      apply mul_left_cancel₀ hu
      rw [hze]
      field_simp
      <;> ring
    rwa [← hz']
  obtain ⟨c,hc⟩ := finite_stable_ratio_ground X hX (v/u) hstable
  apply hvu
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  have hh := congrArg (fun z:L=>z*u) hc
  change (v/u)*u=algebraMap K L c*u at hh
  rw [div_mul_cancel₀ _ hu] at hh
  simpa [Algebra.smul_def] using hh.symm

theorem extension_product_shadow_dim_four
    (X:Submodule K L) [Module.Finite K X] (hX:Module.finrank K X=3)
    (Y:Submodule K L) [Module.Finite K Y] (u v:L)
    (hu:u≠0) (hv:v≠0) (hvu:v∉K∙u)
    (hprod:∀ x∈X,u*x∈Y ∧ v*x∈Y) :
    4≤Module.finrank K Y := by
  let A := X.map (extScale (K:=K) u)
  let B := X.map (extScale (K:=K) v)
  have ha : Module.finrank K A=3 :=
    ((Submodule.equivMapOfInjective _ (extScale_injective u hu) X).finrank_eq.symm).trans hX
  have hb : Module.finrank K B=3 :=
    ((Submodule.equivMapOfInjective _ (extScale_injective v hv) X).finrank_eq.symm).trans hX
  have haY : A≤Y := by rintro _ ⟨x,hx,rfl⟩; exact (hprod x hx).1
  have hbY : B≤Y := by rintro _ ⟨x,hx,rfl⟩; exact (hprod x hx).2
  have hne:A≠B := scaled_subspaces_ne X (by omega) u v hu hv hvu
  have hlt : A<Y := lt_of_le_of_ne haY (fun he=>by
    have hh := Submodule.eq_of_le_of_finrank_le hbY (by rw [← he,hb,ha])
    exact hne (he.trans hh.symm))
  have hd := Submodule.finrank_lt_finrank_of_lt hlt
  omega

#print axioms extScale_injective
#print axioms finite_stable_ratio_ground
#print axioms scaled_subspaces_ne
#print axioms extension_product_shadow_dim_four
end M3NoConic
/- END ORIGINAL ExtensionShadow -/
/- BEGIN ORIGINAL NonlinearComponent -/

/-! Any component of a degenerate generic conic on which the three
source coordinates remain ground-field linearly independent can
contain at most nine literal labels. This handles a nonlinear
discriminant divisor without a function-field valuation theorem. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K L I:Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
variable [Fintype I] [DecidableEq I]

def normalEvaluation (eta f:Fin 3→L) : Matrix (Fin 3) (Fin 3) K→ₗ[K] L where
  toFun M := ∑ p,∑ q,algebraMap K L (M p q)*(f p*eta q)
  map_add' A B := by
    simp only [Matrix.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply,smul_eq_mul,map_mul,Algebra.smul_def,mul_assoc]
    simp_rw [Finset.mul_sum]
    rw [RingHom.id_apply]

theorem normalEvaluation_single (eta f:Fin 3→L) (p q:Fin 3) :
    normalEvaluation (K:=K) eta f (Matrix.single p q 1)=f p*eta q := by
  classical
  simp [normalEvaluation,Matrix.single_apply,ite_and,apply_ite,eq_comm]

theorem normalEvaluation_range_ge_four
    (eta f:Fin 3→L) (heli:LinearIndependent K eta) (p q:Fin 3)
    (hp:f p≠0) (hq:f q∉K∙(f p)) :
    4≤Module.finrank K (normalEvaluation (K:=K) eta f).range := by
  classical
  let X := Submodule.span K (Set.range eta)
  let Y := (normalEvaluation (K:=K) eta f).range
  letI : Module.Finite K X := Module.Finite.span_of_finite K (Set.finite_range eta)
  have hX:Module.finrank K X=3 := by
    rw [show X=Submodule.span K (Set.range eta) from rfl,finrank_span_eq_card heli,Fintype.card_fin]
  have hq0:f q≠0 := by intro he; exact hq (by rw [he]; exact Submodule.zero_mem _)
  have hmem (i:Fin 3) : ∀ x∈X,f i*x∈Y := by
    have hl : X≤Y.comap (extScale (K:=K) (f i)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change f i*eta j∈Y
      exact ⟨Matrix.single i j 1,normalEvaluation_single eta f i j⟩
    exact fun x hx=>hl hx
  exact extension_product_shadow_dim_four X hX Y (f p) (f q) hp hq0 hq
    (fun x hx=>⟨hmem p x hx,hmem q x hx⟩)

theorem nonlinear_component_card_le_nine
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I≤21) (eta f:Fin 3→L)
    (heta:LinearIndependent K eta) (hf:f≠0)
    (G:Finset I) (hG:∀ i∈G,normalEvaluation (K:=K) eta f (T.U i)=0) :
    G.card≤9 := by
  classical
  obtain ⟨p,hp⟩ := M3Pointcap.exists_nonzero_coord hf
  by_cases hex : ∃ q,f q∉K∙(f p)
  · obtain ⟨q,hq⟩ := hex
    let F := normalEvaluation (K:=K) eta f
    have hd := normalEvaluation_range_ge_four eta f heta p q hp hq
    change 4≤Module.finrank K F.range at hd
    have hdim := LinearMap.finrank_range_add_finrank_ker F
    rw [Module.finrank_matrix,Module.finrank_self,mul_one] at hdim
    norm_num at hdim
    have hd' : Module.finrank K F.ker≤5 := by omega
    have hle : labelSpan (K:=K) T.U G≤F.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact LinearMap.mem_ker.mpr (hG i i.property)
    exact literalFiveCapacity_W h.rotate (by simp) (by simp) (by simp) hI G
      ((Submodule.finrank_mono hle).trans hd')
  · push_neg at hex
    choose b hb using fun q=>Submodule.mem_span_singleton.mp (hex q)
    have hb0:b≠0 := by
      intro he
      exact hp (by rw [← hb p,he,Pi.zero_apply,zero_smul])
    let H := (dotLin b).ker
    have hhd := nonzeroForm_ker_finrank (dotLin b)
      (fun he=>hb0 (dotLin_injective (by simpa using he)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hhd
    have hH : Module.finrank K H=2 := by change Module.finrank K H+1=3 at hhd; omega
    have hplane : ∀ i∈G,T.U i∈columnBank H := by
      intro i hi q
      have hh := hG i hi
      have hsum : normalEvaluation (K:=K) eta f (T.U i)=
          f p * (∑ j,(∑ p,b p*T.U i p j) • eta j) := by
        change (∑ p,∑ j,algebraMap K L (T.U i p j)*(f p*eta j))=_
        simp only [Algebra.smul_def,map_sum,Finset.sum_mul,Finset.mul_sum,map_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro q hq
        rw [← hb q,Algebra.smul_def]
        ring
      rw [hsum] at hh
      have hzero := (mul_eq_zero.mp hh).resolve_left hp
      have hcoeff := (Fintype.linearIndependent_iff.mp heta) _ hzero q
      exact LinearMap.mem_ker.mpr hcoeff
    exact (exact_plane_capacity8 h hI H hH G hplane).trans (by omega)

#print axioms normalEvaluation_single
#print axioms normalEvaluation_range_ge_four
#print axioms nonlinear_component_card_le_nine
end M3NoConic
/- END ORIGINAL NonlinearComponent -/
/- BEGIN ORIGINAL GrowthOneShadow -/

/-! Dimension-two growth-one product spaces in an arbitrary extension.
Two scalar multiples of the space intersect in a nonzero vector, so
the space itself has a basis g,h with x*h=y*g. This replaces binary
primitive syzygy classifications. -/
open scoped BigOperators
namespace M3NoConic
variable {K L:Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]

theorem growth_one_two_dimensional
    (X Y:Submodule K L) [Module.Finite K X] [Module.Finite K Y]
    (hX:Module.finrank K X=2) (hY:Module.finrank K Y≤3)
    (x y:L) (hx:x≠0) (hy:y≠0) (hyx:y∉K∙x)
    (hprod:∀ z∈X,x*z∈Y ∧ y*z∈Y) :
    ∃ g g':L,g∈X ∧ g'∈X ∧ g≠0 ∧ g'≠0 ∧ x*g'=y*g ∧
      LinearIndependent K (![g',g] : Fin 2→L) ∧ X=Submodule.span K ({g',g}:Set L) := by
  classical
  let A:=X.map (extScale (K:=K) x)
  let B:=X.map (extScale (K:=K) y)
  have ha:Module.finrank K A=2 :=
    ((Submodule.equivMapOfInjective _ (extScale_injective x hx) X).finrank_eq.symm).trans hX
  have hb:Module.finrank K B=2 :=
    ((Submodule.equivMapOfInjective _ (extScale_injective y hy) X).finrank_eq.symm).trans hX
  have hAY:A≤Y := by rintro _ ⟨z,hz,rfl⟩; exact (hprod z hz).1
  have hBY:B≤Y := by rintro _ ⟨z,hz,rfl⟩; exact (hprod z hz).2
  have hsup := Submodule.finrank_mono (sup_le hAY hBY)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hne:A⊓B≠⊥ := by
    intro he
    rw [he,finrank_bot,ha,hb,add_zero] at hdim
    omega
  obtain ⟨z,hz,hz0⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨g',hg',hz'⟩ := hz.1
  obtain ⟨g,hg,hzg⟩ := hz.2
  change x*g'=z at hz'
  change y*g=z at hzg
  have hg0:g≠0 := by intro he; exact hz0 (by rw [← hzg,he,mul_zero])
  have hg'0:g'≠0 := by intro he; exact hz0 (by rw [← hz',he,mul_zero])
  have hli : LinearIndependent K (![g',g] : Fin 2→L) := by
    apply linearIndependent_fin2.mpr
    refine ⟨hg0,?_⟩
    intro c hc
    change c • g=g' at hc
    have hh := hz'.trans hzg.symm
    rw [← hc,Algebra.smul_def,← mul_assoc] at hh
    have he := mul_right_cancel₀ hg0 hh
    apply hyx
    exact Submodule.mem_span_singleton.mpr ⟨c,by simpa [Algebra.smul_def,mul_comm] using he⟩
  have hspan : X=Submodule.span K ({g',g}:Set L) := by
    have hset : Set.range (![g',g]:Fin 2→L)={g',g} := by
      ext z
      simp [or_comm]
    have hfin := finrank_span_eq_card hli
    rw [hset,Fintype.card_fin] at hfin
    apply (Submodule.eq_of_le_of_finrank_le ?_ (by omega)).symm
    apply Submodule.span_le.mpr
    intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact hg'
    · exact hg
  exact ⟨g,g',hg,hg',hg0,hg'0,hz'.trans hzg.symm,hli,hspan⟩

theorem normalEvaluation_scaled_span
    (eta f:Fin 3→L) (j:Fin 3) :
    (Submodule.span K (Set.range f)).map (extScale (K:=K) (eta j))≤
      (normalEvaluation (K:=K) eta f).range := by
  rintro _ ⟨z,hz,rfl⟩
  let Y := (normalEvaluation (K:=K) eta f).range
  have hle : Submodule.span K (Set.range f)≤Y.comap (extScale (K:=K) (eta j)) := by
    apply Submodule.span_le.mpr
    rintro z ⟨k,rfl⟩
    change eta j*f k∈Y
    exact ⟨Matrix.single k j 1,by rw [normalEvaluation_single]; ring⟩
  exact hle hz

/-- At low shadow rank, two independent source coordinates leave only
a constant normal or the two-dimensional growth-one normal. -/
theorem low_normal_shadow_classification
    (eta f:Fin 3→L) (hf:f≠0) (i j:Fin 3)
    (hi:eta i≠0) (hj:eta j∉K∙(eta i))
    (hshadow:Module.finrank K (normalEvaluation (K:=K) eta f).range≤3) :
    (∃ g:L,g≠0 ∧ ∀ l,f l∈K∙g) ∨
    (∃ g g':L,g≠0 ∧ g'≠0 ∧ eta i*g'=eta j*g ∧
      LinearIndependent K (![g',g]:Fin 2→L) ∧
      Submodule.span K (Set.range f)=Submodule.span K ({g',g}:Set L)) := by
  classical
  let X:=Submodule.span K (Set.range f)
  let Y:=(normalEvaluation (K:=K) eta f).range
  letI : Module.Finite K X := Module.Finite.span_of_finite K (Set.finite_range f)
  have hj0:eta j≠0 := by intro hz; exact hj (by rw [hz]; exact Submodule.zero_mem _)
  have hXmax:Module.finrank K X≤3 := by
    have hh := Submodule.finrank_mono (normalEvaluation_scaled_span (K:=K) eta f i)
    rw [← (Submodule.equivMapOfInjective _ (extScale_injective (K:=K) (eta i) hi) X).finrank_eq] at hh
    exact hh.trans hshadow
  have hprod : ∀ z∈X,eta i*z∈Y ∧ eta j*z∈Y := by
    intro z hz
    exact ⟨normalEvaluation_scaled_span (K:=K) eta f i ⟨z,hz,rfl⟩,
      normalEvaluation_scaled_span (K:=K) eta f j ⟨z,hz,rfl⟩⟩
  have hX2 : Module.finrank K X≤2 := by
    by_contra! hbig
    have he:Module.finrank K X=3 := by omega
    have hh := extension_product_shadow_dim_four X he Y (eta i) (eta j) hi hj0 hj hprod
    change Module.finrank K Y≤3 at hshadow
    omega
  obtain ⟨k,hk⟩ := M3Pointcap.exists_nonzero_coord hf
  have hkX:f k∈X := Submodule.subset_span ⟨k,rfl⟩
  have hle:K∙(f k)≤X := (Submodule.span_singleton_le_iff_mem _ _).mpr hkX
  have hdim := Submodule.finrank_mono hle
  rw [finrank_span_singleton hk] at hdim
  by_cases he:Module.finrank K X=1
  · have hs : K∙(f k)=X := Submodule.eq_of_le_of_finrank_le hle (by rw [he,finrank_span_singleton hk])
    exact Or.inl ⟨f k,hk,fun l=>hs.symm ▸ (Submodule.subset_span ⟨l,rfl⟩ : f l∈X)⟩
  · have h2:Module.finrank K X=2 := by omega
    obtain ⟨g,g',hg,hg',hg0,hg'0,hxy,hli,hspan⟩ := growth_one_two_dimensional X Y h2 hshadow
      (eta i) (eta j) hi hj0 hj hprod
    exact Or.inr ⟨g,g',hg0,hg'0,hxy,hli,hspan⟩

#print axioms growth_one_two_dimensional
#print axioms normalEvaluation_scaled_span
#print axioms low_normal_shadow_classification
end M3NoConic
/- END ORIGINAL GrowthOneShadow -/
