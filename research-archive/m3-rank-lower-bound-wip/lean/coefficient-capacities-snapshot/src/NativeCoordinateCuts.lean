import NativeFourSupport
import CoefficientMaps
import Mathlib.LinearAlgebra.Dual.Basis
/-! Literal coefficient coordinate bases and the exact reduction in
support budget on restricting to chosen coordinate directions. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Nonempty Q]

def restrictedCoeff (T : MatrixTape K P Q S I) (G : Finset I)
    (E : Submodule K (Matrix P S K)) : E→ₗ[K](↥G→K) where
  toFun C i := coeffForm T E i C
  map_add' C D := by funext i; exact map_add _ _ _
  map_smul' c C := by funext i; exact map_smul _ _ _

theorem restrictedCoeff_injective {T : MatrixTape K P Q S I} (h:T.BrentExact)
    (G : Finset I) (E : Submodule K (Matrix P S K)) (hE : supported T G E) :
    Function.Injective (restrictedCoeff T G E) := by
  intro C D he
  apply Subtype.ext
  apply h.gammaLin_injective
  funext i
  by_cases hi:i∈G
  · exact congrFun he ⟨i,hi⟩
  · change T.gamma C.val i=T.gamma D.val i
    rw [hE C.val C.property i hi,hE D.val D.property i hi]

theorem coeffForm_span_top {T : MatrixTape K P Q S I} (h:T.BrentExact)
    (G:Finset I) (E:Submodule K (Matrix P S K)) (hE:supported T G E) :
    Submodule.span K (Set.range fun i:↥G=>coeffForm T E i)=⊤ := by
  classical
  let F:=restrictedCoeff T G E
  let b:Module.Basis (↥G) K (Module.Dual K (↥G→K)):=(Pi.basisFun K (↥G)).dualBasis
  have he : (fun i:↥G=>coeffForm T E i) = fun i=> F.dualMap (b i) := by
    funext i
    apply LinearMap.ext
    intro C
    change coeffForm T E i C=b i (F C)
    simp [b,Module.Basis.dualBasis_apply,Pi.basisFun_repr,F]
    rfl
  rw [he]
  change Submodule.span K (Set.range (F.dualMap ∘ b))=⊤
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (LinearMap.dualMap_surjective_of_injective (restrictedCoeff_injective h G E hE))

structure LiteralTestBasis (T : MatrixTape K P Q S I) (G:Finset I)
    (E:Submodule K (Matrix P S K)) (d:ℕ) where
  label : Fin d↪I
  in_support : ∀ i,label i∈G
  test : Module.Basis (Fin d) K E
  eval : ∀ i j,T.gamma (test i).val (label j)=if i=j then 1 else 0

/-- Select actual coefficient labels rather than an arbitrary basis of
the dual test space. -/
theorem exists_literalTestBasis {T : MatrixTape K P Q S I} (h:T.BrentExact)
    (G:Finset I) (E:Submodule K (Matrix P S K)) (hE:supported T G E)
    (d:ℕ) (hd:Module.finrank K E=d) : Nonempty (LiteralTestBasis T G E d) := by
  classical
  let F:=fun i:↥G=>coeffForm T E i
  have ht:=coeffForm_span_top h G E hE
  have hdim : Module.finrank K (Submodule.span K (Set.range F))=d := by
    rw [show Submodule.span K (Set.range F)=⊤ from ht,finrank_top,Subspace.dual_finrank_eq,hd]
  obtain ⟨v,hv,hspan,hli⟩:=Submodule.exists_fun_fin_finrank_span_eq K (Set.range F)
  let e:=finCongr hdim.symm
  have hvr(i:Fin d):v (e i)∈Set.range F:=hv (e i)
  choose j hj using hvr
  have hje : Function.Injective j := by
    intro x y he
    have hh : v (e x)=v (e y) := by rw [← hj x,← hj y,he]
    exact e.injective (hli.injective hh)
  have heq : F ∘ j = v ∘ e := funext hj
  have hf : LinearIndependent K (F ∘ j) := by
    rw [heq]
    exact hli.comp _ e.injective
  have hs : Submodule.span K (Set.range (F ∘ j))=⊤ := by
    rw [heq,Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ,hspan]
    exact ht
  let D := Module.Basis.mk hf (by rw [hs])
  let B := D.dualBasis.map (Module.evalEquiv K E).symm
  let l : Fin d↪I := ⟨fun i=>(j i).val,fun x y he=>hje (Subtype.ext he)⟩
  refine ⟨⟨l,fun i=>(j i).property,B,?_⟩⟩
  intro i k
  change (F (j k)) (B i)=_
  have hD (k:Fin d): D k=F (j k):=by simp [D]
  rw [← hD]
  change D k ((Module.evalEquiv K E).symm (D.dualBasis i))=_
  rw [Module.apply_evalEquiv_symm_apply,Module.Basis.dualBasis_apply_self]
  simp [eq_comm]

noncomputable def LiteralTestBasis.cut {T: MatrixTape K P Q S I} {G:Finset I}
    {E:Submodule K (Matrix P S K)} {d:ℕ} (b:LiteralTestBasis T G E d) (J:Finset (Fin d)) :
    Submodule K (Matrix P S K) :=
  (Submodule.span K (Set.range fun j:↥J=>b.test j.val)).map E.subtype

noncomputable def LiteralTestBasis.cutSupport {T: MatrixTape K P Q S I} {G:Finset I}
    {E:Submodule K (Matrix P S K)} {d:ℕ} (b:LiteralTestBasis T G E d) (J:Finset (Fin d)) :
    Finset I := by
  classical
  exact G\((Finset.univ\J).map b.label)

theorem LiteralTestBasis.cut_dim {T: MatrixTape K P Q S I} {G:Finset I}
    {E:Submodule K (Matrix P S K)} {d:ℕ} (b:LiteralTestBasis T G E d) (J:Finset (Fin d)) :
    Module.finrank K (b.cut J)=J.card := by
  rw [LiteralTestBasis.cut,← (Submodule.equivMapOfInjective E.subtype Subtype.val_injective _).finrank_eq]
  have hli : LinearIndependent K (fun j:↥J=>b.test j.val):=b.test.linearIndependent.comp _ Subtype.val_injective
  rw [finrank_span_eq_card hli,Fintype.card_coe]

theorem LiteralTestBasis.cut_card {T: MatrixTape K P Q S I} {G:Finset I}
    {E:Submodule K (Matrix P S K)} {d:ℕ} (b:LiteralTestBasis T G E d) (J:Finset (Fin d)) :
    (b.cutSupport J).card=G.card-(d-J.card) := by
  classical
  have hsub : (Finset.univ\J).map b.label ⊆ G := by
    intro i hi
    obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hi
    exact b.in_support j
  simp only [LiteralTestBasis.cutSupport,Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,Finset.card_map,
    Finset.inter_eq_left.mpr (Finset.subset_univ J),Finset.card_univ,Fintype.card_fin]

theorem LiteralTestBasis.cut_supported {T: MatrixTape K P Q S I} {G:Finset I}
    {E:Submodule K (Matrix P S K)} {d:ℕ} (b:LiteralTestBasis T G E d) (J:Finset (Fin d))
    (hE:supported T G E) : supported T (b.cutSupport J) (b.cut J) := by
  classical
  intro C hC i hi
  obtain ⟨v,hv,rfl⟩:=Submodule.mem_map.mp hC
  by_cases hg:i∈G
  · have him : i∈(Finset.univ\J).map b.label := by
      by_contra hn
      exact hi (Finset.mem_sdiff.mpr ⟨hg,hn⟩)
    obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp him
    have hj0:= (Finset.mem_sdiff.mp hj).2
    have hsub : Submodule.span K (Set.range fun j':↥J=>b.test j'.val) ≤
        (coeffForm T E (b.label j)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j',rfl⟩
      apply LinearMap.mem_ker.mpr
      change T.gamma (b.test j'.val).val (b.label j)=0
      have hn : j'.val≠j := fun he=>hj0 (he ▸ j'.property)
      rw [b.eval,if_neg hn]
    exact LinearMap.mem_ker.mp (hsub hv)
  · exact hE v.val v.property i hg

#print axioms exists_literalTestBasis
#print axioms LiteralTestBasis.cut_dim
#print axioms LiteralTestBasis.cut_card
#print axioms LiteralTestBasis.cut_supported
end M3Native
