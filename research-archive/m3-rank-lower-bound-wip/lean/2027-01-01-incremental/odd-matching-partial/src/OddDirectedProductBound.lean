import OddDirectedCode

/-! Exact image and dimension of the directed old-word product, with
no full-support or primitive assumption. The literal two-dimensional
unknown U kernel is the only rank budget used. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem directed_product_image666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (j:Fin 2):
    (directedProduct666 R.T j).map (unknownUMap666 R.T)=K∙R.T.U (oddCsolo666 (flipOld666 j)):=by
  classical
  let T:=R.T
  let i:=oddCsolo666 (flipOld666 j)
  let A:=directedProduct666 T j
  let f:=unknownUMap666 T
  apply le_antisymm
  · rintro x ⟨v,⟨w,⟨a,rfl⟩,rfl⟩,rfl⟩
    change f ((unknownBeta666 T j)*(unknownGamma666 T a))∈_
    rw [directed_native_sum666 R D j a]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    have hβ:oddBetaRow666 T i (oldAxis j)≠0:=old_Csolo_beta_nonzero666 R D j
    have hγ:wRow T (basisE 2) i≠0:=by
      intro he
      have hh:i∉oddBunion:=by fin_cases j <;> decide
      exact hh ((D.Wrow i).mp he)
    obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hγ
    let a:V:=basisE p
    have ha:dotProduct (wRow T (basisE 2) i) a≠0:=by simpa [a,basisE,dotProduct] using hp
    let c:K:=-(oddBetaRow666 T i (oldAxis j)*dotProduct (wRow T (basisE 2) i) a)
    have hc:c≠0:=neg_ne_zero.mpr (mul_ne_zero hβ ha)
    let v:=unknownBeta666 T j*unknownGamma666 T a
    have hv:v∈A:=⟨unknownGamma666 T a,⟨a,rfl⟩,rfl⟩
    have he:f v=c•T.U i:=directed_native_sum666 R D j a
    refine ⟨c⁻¹•v,Submodule.smul_mem _ _ hv,?_⟩
    rw [map_smul,he,smul_smul,inv_mul_cancel₀ hc,one_smul]

def directedOldProduct666 (T:Tape):Submodule K (OddN→K):=directedProduct666 T 0⊔directedProduct666 T 1

theorem Csolo_independent666 (R:NormalOdd666 K):
    LinearIndependent K (![R.T.U (oddCsolo666 0),R.T.U (oddCsolo666 1)]:Fin 2→M):=by
  have ha:R.T.U (oddCsolo666 0)∈pointBank (basisE (0:Fin 3)):=R.oldC_U_point666 0 _ (by decide)
  have hb:R.T.U (oddCsolo666 1)∈pointBank (basisE (1:Fin 3)):=R.oldC_U_point666 1 _ (by decide)
  have hn:=minimal_U_nonzero (exact_minimal21 R.exact (by simp))
  apply linearIndependent_fin2.mpr
  refine ⟨hn _,fun c hc=>?_⟩
  change c•R.T.U (oddCsolo666 1)=R.T.U (oddCsolo666 0) at hc
  have hh:R.T.U (oddCsolo666 0)∈pointBank (basisE (1:Fin 3)):=hc ▸ Submodule.smul_mem _ c hb
  have hlines:(K∙(basisE (0:Fin 3):V))≠K∙basisE (1:Fin 3):=by
    intro he
    exact oddBasisDistinct (K:=K) 0 1 (by decide) (by rw [←he];exact Submodule.mem_span_singleton_self _)
  have hd:=pointBank_disjoint_of_distinct (Q:=Fin 3) (basisE (0:Fin 3):V) (basisE (1:Fin 3)) (oddBasisNZ _) (oddBasisNZ _) hlines
  exact hn _ (Submodule.disjoint_def.mp hd _ ha hh)

theorem directed_old_product_image_rank666 (R:NormalOdd666 K) (D:OddSixAxes666 R):
    Module.finrank K ((directedOldProduct666 R.T).map (unknownUMap666 R.T))=2:=by
  rw [directedOldProduct666,Submodule.map_sup,directed_product_image666 R D 0,directed_product_image666 R D 1]
  have he:K∙R.T.U (oddCsolo666 (flipOld666 0))⊔K∙R.T.U (oddCsolo666 (flipOld666 1))=
      Submodule.span K ({R.T.U (oddCsolo666 0),R.T.U (oddCsolo666 1)}:Set M):=by
    rw [←Submodule.span_union]
    congr 1
    ext x
    simp [flipOld666,or_comm]
  rw [he,←pair_range730,finrank_span_eq_card (Csolo_independent666 R),Fintype.card_fin]

theorem directed_old_product_dim666 (R:NormalOdd666 K) (D:OddSixAxes666 R):
    2≤Module.finrank K (directedOldProduct666 R.T)∧
    Module.finrank K (directedOldProduct666 R.T)≤4:=by
  let P:=directedOldProduct666 R.T
  let f:=unknownUMap666 R.T
  let g:=f.domRestrict P
  have he:=LinearMap.finrank_range_add_finrank_ker g
  have hr:g.range=P.map f:=by
    ext v
    constructor
    · rintro ⟨x,rfl⟩;exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩;exact ⟨⟨x,hx⟩,rfl⟩
  rw [hr,directed_old_product_image_rank666 R D] at he
  have hsub:g.ker.map P.subtype≤f.ker:=by rintro x ⟨v,hv,rfl⟩;exact hv
  have hmono:=Submodule.finrank_mono hsub
  rw [←(Submodule.equivMapOfInjective P.subtype Subtype.val_injective g.ker).finrank_eq,unknown_U_relrank666 R D] at hmono
  have hdim : Module.finrank K ↥P=2+Module.finrank K ↥g.ker:=he.symm
  have hk : Module.finrank K ↥g.ker≤2:=hmono
  change 2≤Module.finrank K ↥P ∧ Module.finrank K ↥P≤4
  rw [hdim]
  omega

#print axioms directed_product_image666
#print axioms directed_old_product_image_rank666
#print axioms directed_old_product_dim666
end M3Odd222
