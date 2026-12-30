import NormalResponse
import PhysicalDimension
/-! Dimension of an adjusted native physical-response space for a single
rank-one normal complement. The third output family can lose only the
intersection with the normal's induced physical rowbank. -/
open scoped BigOperators Matrix
noncomputable section
namespace M3Foundation
open M3Native M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def NormalComplement.correctionLin {N : Submodule K (Matrix Q S K)} (D : NormalComplement (J:=Unit) N)
    (theta : Q→K) : Matrix P S K→ₗ[K](Matrix S P K→ₗ[K](Q→K)) where
  toFun C := D.correction C theta ()
  map_add' C E := by
    apply LinearMap.ext
    intro X
    change dotProduct (D.s ()) theta • (((D.basis ()).val*X*(C+E)).mulVec (D.a ()))=_
    simp [NormalComplement.correction,Matrix.mul_add,Matrix.add_mulVec,smul_add]
  map_smul' c C := by
    apply LinearMap.ext
    intro X
    change dotProduct (D.s ()) theta • (((D.basis ()).val*X*(c • C)).mulVec (D.a ()))=_
    rw [Matrix.mul_smul,Matrix.smul_mulVec]
    exact smul_comm _ _ _

def NormalComplement.adjustedRankMapLin {N : Submodule K (Matrix Q S K)} (D : NormalComplement (J:=Unit) N)
    (theta : Q→K) : Matrix P S K→ₗ[K](Matrix S P K→ₗ[K](Q→K)) :=
  physicalRankMapLin theta-D.correctionLin theta

theorem NormalComplement.adjustedRankMapLin_apply {N : Submodule K (Matrix Q S K)}
    (D : NormalComplement (J:=Unit) N) (theta : Q→K) (C : Matrix P S K) :
    D.adjustedRankMapLin theta C=physicalRankMap C theta-D.correction C theta () := rfl

theorem NormalComplement.correction_zero_of_ann {N : Submodule K (Matrix Q S K)}
    (D : NormalComplement (J:=Unit) N) (theta : Q→K) (h : dotProduct (D.s ()) theta=0)
    (C : Matrix P S K) : D.correction C theta ()=0 := by
  apply LinearMap.ext
  intro X
  change dotProduct (D.s ()) theta • (((D.basis ()).val*X*C).mulVec (D.a ()))=0
  rw [h,zero_smul]

theorem NormalComplement.correction_row_projection {N : Submodule K (Matrix Q S K)}
    (D : NormalComplement (J:=Unit) N) (theta : Q→K) (C : Matrix P S K) :
    (dotLin (D.s ())).comp (D.correction C theta ())=
    dotProduct (D.s ()) theta • tracePairLin
      (Matrix.vecMulVec (C.mulVec (D.a ())) (Matrix.vecMul (D.s ()) (D.basis ()).val)) := by
  apply linearMap_ext_outer
  intro x v
  change dotProduct (D.s ()) (D.correction C theta () (Matrix.vecMulVec x v))=_
  rw [D.correction_outer,dotProduct_smul]
  change _=dotProduct (D.s ()) theta*tracePairLin
    (Matrix.vecMulVec (C.mulVec (D.a ())) (Matrix.vecMul (D.s ()) (D.basis ()).val)) (Matrix.vecMulVec x v)
  rw [tracePairLin_outer,Matrix.vecMul_vecMulVec,← Matrix.dotProduct_mulVec]
  simp only [dotProduct_smul,smul_dotProduct,smul_eq_mul,Matrix.dotProduct_mulVec] <;> ring

theorem NormalComplement.adjusted_row_projection {N : Submodule K (Matrix Q S K)}
    (D : NormalComplement (J:=Unit) N) (theta : Q→K) (C : Matrix P S K) :
    (dotLin (D.s ())).comp (D.adjustedRankMapLin theta C)=
      dotProduct (D.s ()) theta • tracePairLin
        (C-Matrix.vecMulVec (C.mulVec (D.a ())) (Matrix.vecMul (D.s ()) (D.basis ()).val)) := by
  apply LinearMap.ext
  intro X
  have he:=LinearMap.congr_fun (D.correction_row_projection theta C) X
  change dotProduct (D.s ()) (D.correction C theta () X)=_ at he
  change dotProduct (D.s ()) (physicalRankMap C theta X-D.correction C theta () X)=_
  rw [dotProduct_sub,he]
  change dotProduct (D.s ()) (tracePairLin C X • theta)-
    dotProduct (D.s ()) theta*tracePairLin _ X=_
  rw [dotProduct_smul,smul_eq_mul]
  change _=dotProduct (D.s ()) theta*tracePairLin (_-_) X
  have hlin : tracePairLin (C-Matrix.vecMulVec (C.mulVec (D.a ())) (Matrix.vecMul (D.s ()) (D.basis ()).val)) X=
    tracePairLin C X-tracePairLin (Matrix.vecMulVec (C.mulVec (D.a ())) (Matrix.vecMul (D.s ()) (D.basis ()).val)) X := by
    simp [tracePairLin,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [hlin]
  ring

theorem two_physical_maps_zero {a b : Q→K} (hli : LinearIndependent K (![a,b]:Fin 2→Q→K))
    (C E : Matrix P S K) (h : physicalRankMap C a+physicalRankMap E b=0) : C=0∧E=0 := by
  obtain ⟨x,y,hax,hay,hbx,hby⟩:=dual_pair a b hli
  constructor
  · apply tracePairLin_injective
    apply LinearMap.ext
    intro X
    have he := congrArg (fun f : Matrix S P K→ₗ[K](Q→K)=>dotProduct x (f X)) h
    simp only [LinearMap.add_apply,LinearMap.zero_apply,dotProduct_zero] at he
    change dotProduct x (tracePairLin C X • a+tracePairLin E X • b)=0 at he
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hax,hay,
      smul_eq_mul,smul_eq_mul,mul_one,mul_zero,add_zero] at he
    simpa [tracePairLin] using he
  · apply tracePairLin_injective
    apply LinearMap.ext
    intro X
    have he := congrArg (fun f : Matrix S P K→ₗ[K](Q→K)=>dotProduct y (f X)) h
    simp only [LinearMap.add_apply,LinearMap.zero_apply,dotProduct_zero] at he
    change dotProduct y (tracePairLin C X • a+tracePairLin E X • b)=0 at he
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hbx,hby,
      smul_eq_mul,smul_eq_mul,mul_zero,mul_one,zero_add] at he
    simpa [tracePairLin] using he

noncomputable def normalCombined {N : Submodule K (Matrix Q S K)} (D : NormalComplement (J:=Unit) N)
    (E : Submodule K (Matrix P S K)) (eta theta theta' : Q→K) :
    (Matrix P S K×E×E)→ₗ[K](Matrix S P K→ₗ[K](Q→K)) where
  toFun x := physicalRankMapLin eta x.1+physicalRankMapLin theta x.2.1.val+D.adjustedRankMapLin theta' x.2.2.val
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add]; abel
  map_smul' c x := by
    change physicalRankMapLin eta (c • x.1)+physicalRankMapLin theta (c • x.2.1.val)+
      D.adjustedRankMapLin theta' (c • x.2.2.val)=c • (_+_+_)
    simp only [map_smul,smul_add,RingHom.id_apply]

theorem normal_response_dimension_singleton
    {N : Submodule K (Matrix Q S K)} (D : NormalComplement (J:=Unit) N)
    (E : Submodule K (Matrix P S K)) (L : Submodule K (Matrix S P K→ₗ[K](Q→K)))
    (eta theta theta' : Q→K) (hli : LinearIndependent K (![eta,theta]:Fin 2→Q→K))
    (hη:dotProduct (D.s ()) eta=0) (hθ:dotProduct (D.s ()) theta=0)
    (hθ':dotProduct (D.s ()) theta'=1)
    (hEta : ∀ C,physicalRankMap C eta∈L)
    (hE : ∀ C∈E,∀ ξ,D.adjustedRankMapLin ξ C∈L) :
    Fintype.card P*Fintype.card S+2*Module.finrank K E≤
      Module.finrank K L+Module.finrank K (E⊓rowOnlyBank (P:=P) (K∙Matrix.vecMul (D.s ()) (D.basis ()).val) : Submodule K (Matrix P S K)) := by
  let F:=normalCombined D E eta theta theta'
  let H:=E⊓rowOnlyBank (P:=P) (K∙Matrix.vecMul (D.s ()) (D.basis ()).val)
  have hF : F.range≤L := by
    rintro y ⟨x,rfl⟩
    have he := hE x.2.1.val x.2.1.property theta
    rw [D.adjustedRankMapLin_apply,D.correction_zero_of_ann theta hθ,sub_zero] at he
    exact L.add_mem (L.add_mem (hEta x.1) he) (hE x.2.2.val x.2.2.property theta')
  have hk (x:F.ker) : x.val.2.2.val∈H := by
    refine ⟨x.val.2.2.property,?_⟩
    have he:=congrArg (fun f : Matrix S P K→ₗ[K](Q→K)=>(dotLin (D.s ())).comp f) (LinearMap.mem_ker.mp x.property)
    simp only [LinearMap.comp_zero] at he
    change (dotLin (D.s ())).comp
      (physicalRankMap x.val.1 eta+physicalRankMap x.val.2.1.val theta+
        D.adjustedRankMapLin theta' x.val.2.2.val)=0 at he
    simp only [LinearMap.comp_add] at he
    have hzero (C:Matrix P S K) (ξ:Q→K) (hh:dotProduct (D.s ()) ξ=0) :
        (dotLin (D.s ())).comp (physicalRankMap C ξ)=0 := by
      apply LinearMap.ext
      intro X
      change dotProduct (D.s ()) (tracePairLin C X • ξ)=0
      rw [dotProduct_smul,hh,smul_zero]
    rw [hzero _ eta hη,hzero _ theta hθ,zero_add,zero_add,D.adjusted_row_projection,hθ',one_smul] at he
    have he' : tracePairLin (x.val.2.2.val-Matrix.vecMulVec (x.val.2.2.val.mulVec (D.a ()))
      (Matrix.vecMul (D.s ()) (D.basis ()).val))=tracePairLin 0 := by
      rw [he]
      apply LinearMap.ext
      intro X
      simp [tracePairLin]
    have hC:=sub_eq_zero.mp (tracePairLin_injective he')
    rw [hC]
    intro p
    change (x.val.2.2.val.mulVec (D.a ())) p • Matrix.vecMul (D.s ()) (D.basis ()).val∈_
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  let Kmap : F.ker→ₗ[K]H := {
    toFun x:=⟨x.val.2.2.val,hk x⟩
    map_add' x y:=rfl
    map_smul' a x:=rfl }
  have hk0 : Kmap.ker=⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hlast : x.val.2.2.val=0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hlast' : x.val.2.2=0 := Subtype.ext hlast
    have he:=LinearMap.mem_ker.mp x.property
    change physicalRankMap x.val.1 eta+physicalRankMap x.val.2.1.val theta+D.adjustedRankMapLin theta' x.val.2.2.val=0 at he
    rw [hlast,map_zero,add_zero] at he
    obtain ⟨h0,h1⟩:=two_physical_maps_zero hli x.val.1 x.val.2.1.val he
    rw [Submodule.mem_bot]
    apply Subtype.ext
    apply Prod.ext h0
    exact Prod.ext (Subtype.ext h1) hlast'
  have hi:Function.Injective Kmap:=by
    intro x y he
    have hh : x-y∈Kmap.ker := by
      apply LinearMap.mem_ker.mpr
      exact (map_sub Kmap x y).trans (by rw [he,sub_self])
    rw [hk0,Submodule.mem_bot] at hh
    exact sub_eq_zero.mp hh
  have hK:=LinearMap.finrank_le_finrank_of_injective hi
  have hd:=LinearMap.finrank_range_add_finrank_ker F
  have hR:=Submodule.finrank_mono hF
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_matrix,Module.finrank_self,mul_one] at hd
  change Module.finrank K F.ker≤Module.finrank K H at hK
  change Module.finrank K F.range≤Module.finrank K L at hR
  change _≤Module.finrank K L+Module.finrank K H
  omega

#print axioms normal_response_dimension_singleton
end M3Foundation
