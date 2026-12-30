import CNoConicProof01
import CNoConicProof04
import StationaryProbes
import TwoDimBank
import StationaryRanks
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/- BEGIN ORIGINAL RowMassBank -/
/-! Strengthen native row mass to an actual full physical rowbank
inclusion. This lets the companion station argument exploit a fixed
row pointbank by a direct dimension sum, without choosing a quotient. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K P Q S I:Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem rowOnlyBank_le_activeV
    {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (G:Finset I) (E:Submodule K (Matrix P S K))
    (hE:supported T G E) :
    rowOnlyBank (P:=Q) (rowAggregate E)≤activeV T G := by
  let tr := (Matrix.transposeLinearEquiv P S K K).toLinearMap
  have hE' : supported T.reverse.rotate G (E.map tr) := by
    rintro C ⟨C',hC',rfl⟩ i hi
    change T.reverse.rotate.gamma C'.transpose i=0
    rw [transpose_gamma]
    exact hE C' hC' i hi
  have hU := columnBank_le_activeU h.reverse.rotate G (E.map tr) hE'
  let trV:Matrix Q S K→ₗ[K] Matrix S Q K:=(Matrix.transposeLinearEquiv Q S K K).toLinearMap
  have he:activeU T.reverse.rotate G=(activeV T G).map trV := by
    unfold activeU activeV
    rw [Submodule.map_span]
    congr 1
    ext M
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨T.V i,⟨i,rfl⟩,rfl⟩
    · rintro ⟨M,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
  intro M hM
  have hm:M.transpose∈activeU T.reverse.rotate G := hU (fun j=>hM j)
  rw [he] at hm
  obtain ⟨V,hV,hVM⟩:=hm
  have he':V=M := by
    change V.transpose=M.transpose at hVM
    exact Matrix.transpose_injective hVM
  rwa [← he']

theorem singleton_rowAggregate (C:Matrix P S K) :
    rowAggregate (K∙C)=C.transpose.mulVecLin.range := by
  classical
  let tr:Matrix P S K→ₗ[K] Matrix S P K:=(Matrix.transposeLinearEquiv P S K K).toLinearMap
  have he:(K∙C).map tr=K∙C.transpose := by
    rw [Submodule.map_span]
    simp [tr]
  unfold rowAggregate
  rw [he]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨M,hM,j,rfl⟩
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hM
    refine ⟨Pi.single j a,?_⟩
    change C.transpose.mulVec (Pi.single j a)=(fun k=>M k j)
    rw [← ha]
    funext k
    simp [Matrix.mulVec,dotProduct,Pi.single_apply,Matrix.smul_apply,mul_comm]
  · rintro z ⟨x,rfl⟩
    have he':C.transpose.mulVec x=∑ j,x j • (fun k=>C.transpose k j) := by
      funext k
      simp [Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
    change C.transpose.mulVec x∈colAggregate (K∙C.transpose)
    rw [he']
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨C.transpose,
      Submodule.subset_span (by simp),j,rfl⟩)

theorem row_only_banks_disjoint
    (H R:Submodule K (S→K)) (hHR:H⊓R=⊥) :
    rowOnlyBank (P:=Q) H⊓rowOnlyBank (P:=Q) R=⊥ := by
  apply bot_unique
  intro M hM
  change M=0
  ext j k
  have hrow:(fun p=>M j p)∈H⊓R := ⟨hM.1 j,hM.2 j⟩
  rw [hHR,Submodule.mem_bot] at hrow
  exact congrFun hrow k

theorem rowbank_fixed_point_rank_budget [IsAlgClosed K]
    {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (G:Finset I) (C:Matrix P S K)
    (hC:∀ i∉G,T.gamma C i=0)
    (p:S→K) (hp:p≠0)
    (hfixed:rowOnlyBank (P:=Q) (K∙p)≤activeV T G)
    (hdisj:(K∙p)⊓C.transpose.mulVecLin.range=⊥) :
    Fintype.card Q+Fintype.card Q*Module.finrank K C.transpose.mulVecLin.range≤
      Module.finrank K (activeV T G) := by
  let E:=K∙C
  have hE:supported T G E := by
    intro C' hC' i hi
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hC'
    rw [← ha]
    change T.gammaLin (a • C) i=0
    rw [map_smul,Pi.smul_apply]
    change a • T.gamma C i=0
    rw [hC i hi,smul_zero]
  have hmass:=rowOnlyBank_le_activeV h G E hE
  change rowOnlyBank (P:=Q) (rowAggregate (K∙C))≤activeV T G at hmass
  rw [singleton_rowAggregate] at hmass
  let H:=rowOnlyBank (P:=Q) (K∙p)
  let R:=rowOnlyBank (P:=Q) C.transpose.mulVecLin.range
  have hd:=Submodule.finrank_sup_add_finrank_inf_eq H R
  rw [show H⊓R=⊥ from row_only_banks_disjoint (Q:=Q) _ _ hdisj,finrank_bot,add_zero] at hd
  have hle:=Submodule.finrank_mono (sup_le hfixed hmass)
  unfold H R at hd
  rw [rowOnlyBank_finrank,rowOnlyBank_finrank,finrank_span_singleton hp,mul_one] at hd
  omega

#print axioms rowOnlyBank_le_activeV
#print axioms singleton_rowAggregate
#print axioms row_only_banks_disjoint
#print axioms rowbank_fixed_point_rank_budget
end M3NoConic
/- END ORIGINAL RowMassBank -/
/- BEGIN ORIGINAL Plane8TopCode -/

/-! The no-conic support-eight branch has precisely the existing
physical plane-eight exterior code (after two cyclic rotations).
Its four-dimensional source can be represented without quotienting:
the physical double bank H × R complementary to the fixed normal.
A nonzero top test supported on the eight small labels would force
six output dimensions rather than five. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3SharpPlane
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def thinTopAlpha
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (J:Finset I)
    (H R:Submodule K (Fin 3→K)) :
    doubleBank H R→ₗ[K] ({i//i∈J}→K) :=
  (exteriorAlpha T J).domRestrict (doubleBank H R)

theorem thinTopAlpha_injective
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (p:Fin 3→K) (hp:p≠0)
    (H R:Submodule K (Fin 3→K)) (hRdisj:(K∙p)⊓R=⊥)
    (hsmall:Module.finrank K (activeU T.rotate.rotate G)=5)
    (hpoint:rowOnlyBank (K∙p)≤activeU T.rotate.rotate G) :
    Function.Injective (thinTopAlpha T (Finset.univ\G) H R) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro A hA
  have ha:∀ i∉G,T.alpha A.val i=0 := by
    intro i hi
    have hh:=congrFun (LinearMap.mem_ker.mp hA) ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩
    exact hh
  have hrange:A.val.transpose.mulVecLin.range≤R := by
    rintro z ⟨x,rfl⟩
    simpa [rowApply,Matrix.mulVecLin_apply,Matrix.mulVec,Matrix.vecMul,dotProduct,mul_comm] using
      rowApply_mem_rowBank H R A.val A.property x
  have hdisj:(K∙p)⊓A.val.transpose.mulVecLin.range=⊥ := by
    apply bot_unique
    calc
      _ ≤ (K∙p)⊓R := inf_le_inf_left _ hrange
      _ = ⊥ := hRdisj
  have hb:=rowbank_fixed_point_rank_budget h.rotate G A.val ha p hp hpoint hdisj
  change Fintype.card (Fin 3)+Fintype.card (Fin 3)*Module.finrank K A.val.transpose.mulVecLin.range≤
    Module.finrank K (activeU T.rotate.rotate G) at hb
  rw [Fintype.card_fin,hsmall] at hb
  have hz:A.val.transpose.mulVecLin.range=⊥:=Submodule.finrank_eq_zero.mp (by omega)
  have he:A.val.transpose.mulVecLin=0:=LinearMap.range_eq_bot.mp hz
  have hzero:A.val=0:=by
    ext q p
    have he' := LinearMap.congr_fun he (Pi.single q (1:K))
    have hh:=congrFun he' p
    change A.val.transpose.mulVec (Pi.single q 1) p=0 at hh
    rwa [Matrix.mulVec_single_one] at hh
  change A=0
  exact Subtype.ext hzero

theorem thinTopAlpha_range
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (G:Finset I) (h8:G.card=8)
    (p r:Fin 3→K) (hp:p≠0) (hr:r≠0)
    (H R:Submodule K (Fin 3→K))
    (hH:Module.finrank K H=2) (hR:Module.finrank K R=2) (hHker:H=(dotLin r).ker)
    (hRdisj:(K∙p)⊓R=⊥)
    (hsmall:Module.finrank K (activeU T.rotate.rotate G)=5)
    (hpoint:rowOnlyBank (K∙p)≤activeU T.rotate.rotate G)
    (hplane:∀ i∈G,wRow T.rotate.rotate r i=0)
    (houtside:∀ i∉G,wRow T.rotate.rotate r i≠0) :
    let J:=Finset.univ\G
    let A:=thinTopAlpha T J H R
    Function.Injective A ∧ A.range=(exteriorBeta T.rotate.rotate r J).range ∧
      Module.finrank K A.range=4 := by
  classical
  dsimp only
  let J:=Finset.univ\G
  let A:=thinTopAlpha T J H R
  let B:=exteriorBeta T.rotate.rotate r J
  have ha:=thinTopAlpha_injective h G p hp H R hRdisj hsmall hpoint
  have hA:= (LinearEquiv.ofInjective A ha).finrank_eq
  change Module.finrank K (doubleBank H R)=Module.finrank K A.range at hA
  rw [doubleBank_finrank_two_left H R hH,hR] at hA
  have hle:A.range≤B.range := by
    rintro z ⟨C,rfl⟩
    have hc:leftApply r C.val=0 := by
      funext j
      have hh:(fun k=>C.val k j)∈(dotLin r).ker:=(show H≤(dotLin r).ker from hHker.le) (C.property.1 j)
      simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin] using LinearMap.mem_ker.mp hh
    exact ⟨⟨C.val,hc⟩,rfl⟩
  have hJ8:(Finset.univ\J).card=8 := by
    have he:Finset.univ\J=G:=by ext i; simp [J]
    rw [he,h8]
  have hB:=exterior_plane8_code_rank h.rotate.rotate (by simp) (by simp) (by simp) hI r hr J hJ8
    (fun i hi=>hplane i (by simpa [J] using hi))
    (fun i hi=>houtside i (Finset.mem_sdiff.mp hi).2)
  change Module.finrank K B.range=4 at hB
  change Function.Injective A ∧ A.range=B.range ∧ Module.finrank K A.range=4
  refine ⟨ha,Submodule.eq_of_le_of_finrank_le hle (by omega),by omega⟩

#print axioms thinTopAlpha_injective
#print axioms thinTopAlpha_range
end M3NoConic
/- END ORIGINAL Plane8TopCode -/
/- BEGIN ORIGINAL FixedSecondNativeClosure -/
/-! Fixed second normal terminal on the eight-label branch.
A source fibre projector of rank at most one misses a nonzero test
on the two-dimensional other-normal rowline. Native multiplication
then annihilates its entire three-dimensional output rowpoint under
that output projector. The abstract stationary dimension budget
contradiction is discharged on the actual physical line. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3SharpPlane
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]

theorem fixed_second_native_projector_zero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (J:Finset I) (t:{i//i∈J}→K) (l:K)
    (P:Matrix (Fin 3) (Fin 3) K→ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (hP:∀ i:{i//i∈J},t i≠l→P (T.W i.val)=0)
    (A:Matrix (Fin 3) (Fin 3) K) (hA:A≠0)
    (b:Fin 3→K) (hb:b≠0) (hrow:A∈rowOnlyBank (K∙b))
    (hsmall:∀ i∉J,T.alpha A i=0)
    (hbig:∀ i:{i//i∈J},t i=l→T.alpha A i.val=0) :
    ∀ M∈rowOnlyBank (P:=Fin 3) (K∙b),P M=0 := by
  intro M hM
  obtain ⟨a,rfl⟩:=rowBank_outer b A hrow
  have ha:a≠0 := by intro hz; exact hA (by simp [hz])
  obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord ha
  let z:Fin 3→K:=Pi.single q ((a q)⁻¹)
  have hz:dotProduct z a=1 := by simp [z,dotProduct,Pi.single_apply,hq]
  obtain ⟨s,rfl⟩:=rowBank_outer b M hM
  have hh:=congrArg P (h.mul_eq (Matrix.vecMulVec a b) (Matrix.vecMulVec s z))
  rw [map_sum,Matrix.vecMulVec_mul_vecMulVec,hz,one_smul] at hh
  simp_rw [map_smul] at hh
  have hzero:∀ i,(T.alpha (Matrix.vecMulVec a b) i*T.beta (Matrix.vecMulVec s z) i) • P (T.W i)=0 := by
    intro i
    by_cases hi:i∈J
    · by_cases ht:t ⟨i,hi⟩=l
      · rw [hbig ⟨i,hi⟩ ht,zero_mul,zero_smul]
      · rw [hP ⟨i,hi⟩ ht,smul_zero]
    · rw [hsmall i hi,zero_mul,zero_smul]
  simpa [hzero] using hh.symm

theorem fixed_second_physical_stationary
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (J:Finset I) (t:{i//i∈J}→K)
    (H R:Submodule K (Fin 3→K)) (hH:Module.finrank K H=2)
    (b:Fin 3→K) (hb:b≠0) (hbR:b∈R)
    (hsmall:∀ a∈H,∀ i∉J,T.alpha (Matrix.vecMulVec a b) i=0)
    (A:K→doubleBank H R→ₗ[K] doubleBank H R)
    (P:K→Matrix (Fin 3) (Fin 3) K→ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (hA:∑ l:{l//l∈Finset.univ.image t},Module.finrank K (A l.val).range=4)
    (hAc:∀ l x,thinTopAlpha T J H R (A l x)=fibreLin t l (thinTopAlpha T J H R x))
    (hP:∀ l i, t i≠l→P l (T.W i.val)=0)
    (hPsum:∀ y,∑ l∈Finset.univ.image t,P l y=y)
    (hPrank:∀ l∈Finset.univ.image t,Module.finrank K ((rowOnlyBank (P:=Fin 3) (K∙b)).map (P l))≤1) :
    False := by
  classical
  let E:=doubleBank H R
  let F:H→ₗ[K] E :=
    { toFun := fun a=>⟨Matrix.vecMulVec a.val b,outer_mem_doubleBank a.property hbR⟩
      map_add' := by intro a a'; apply Subtype.ext; ext q p; simp [Matrix.vecMulVec_apply,add_mul]
      map_smul' := by intro c a; apply Subtype.ext; ext q p; simp [Matrix.vecMulVec_apply,mul_assoc] }
  have hFinj:Function.Injective F := by
    intro a a' he
    apply Subtype.ext
    funext j
    obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hb
    have hh:=congrFun (congrFun (congrArg Subtype.val he) j) q
    change a.val j*b q=a'.val j*b q at hh
    exact mul_right_cancel₀ hq hh
  let E₀:=F.range
  have hE₀:Module.finrank K E₀=2:=(LinearEquiv.ofInjective F hFinj).finrank_eq.symm.trans hH
  let L:=rowOnlyBank (P:=Fin 3) (K∙b)
  have hL:Module.finrank K L=3:=by unfold L; rw [rowOnlyBank_finrank,finrank_span_singleton hb,Fintype.card_fin,mul_one]
  let J₀:={l//l∈Finset.univ.image t}
  letI : Fintype J₀:=inferInstanceAs (Fintype {l//l∈Finset.univ.image t})
  have hsum:∀ M∈L,∑ l:J₀,P l.val M=M := by
    intro M hM
    change (∑ l∈(Finset.univ.image t).attach,P l.val M)=M
    exact (Finset.sum_attach (Finset.univ.image t) (fun l:K=>P l M)).trans (hPsum M)
  refine fixed_second_normal_stationary_impossible E₀ hE₀ L hL
    (fun l:J₀=>A l.val) (fun l:J₀=>P l.val) hA.le
    (fun l=>hPrank l.val l.property) hsum ?_
  intro l
  rintro ⟨C,hC,hC0,hAcl⟩ M hM
  have hCval:C.val≠0 := fun he=>hC0 (Subtype.ext he)
  obtain ⟨a,rfl⟩:=hC
  have hrow:(F a).val∈rowOnlyBank (K∙b) := by
    intro j
    exact Submodule.mem_span_singleton.mpr ⟨a.val j,rfl⟩
  have hbig:∀ i:{i//i∈J},t i=l.val→T.alpha (F a).val i.val=0 := by
    intro i hi
    have he:=congrFun (hAc l.val (F a)) i
    rw [hAcl,map_zero] at he
    change 0=fibrePart t l.val (thinTopAlpha T J H R (F a)) i at he
    simp [fibrePart,hi] at he
    exact he.symm
  exact fixed_second_native_projector_zero h J t l.val (P l.val) (hP l.val)
    (F a).val hCval b hb hrow (hsmall a.val a.property) hbig M hM

#print axioms fixed_second_native_projector_zero
#print axioms fixed_second_physical_stationary
end M3NoConic
/- END ORIGINAL FixedSecondNativeClosure -/
/- BEGIN ORIGINAL InjectiveCoordinateTransport -/

/-! Independent generic transport of linear independence. No physical
matrix, submodule subtype or coordinate-map implementation is unfolded
in this lemma. -/
namespace M3NoConic
universe u v w z
variable {K:Type u} {X:Type v} {Y:Type w} {J:Type z}
variable [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

theorem injective_linearMap_preserves_LI
    (D:X→ₗ[K] Y) (hinj:Function.Injective D) (A:J→X)
    (hli:LinearIndependent K A) : LinearIndependent K (fun j=>D (A j)) := by
  exact hli.map_injOn D hinj.injOn

theorem injective_linearMap_preserves_LI_eq
    (D:X→ₗ[K] Y) (hinj:Function.Injective D) (A:J→X) (B:J→Y)
    (he:∀ j,D (A j)=B j) (hli:LinearIndependent K A) : LinearIndependent K B := by
  have hh:LinearIndependent K (D ∘ A):=hli.map_injOn D hinj.injOn
  have heq:D ∘ A=B:=funext he
  rwa [heq] at hh

#print axioms injective_linearMap_preserves_LI
#print axioms injective_linearMap_preserves_LI_eq
end M3NoConic
/- END ORIGINAL InjectiveCoordinateTransport -/
/- BEGIN ORIGINAL RankOneCommonComposition -/
/-! Three independent rank-one operators between two-dimensional
spaces cannot have the same composition with a nonzero map. The
rank-one composite case is proved by their shared kernel; the zero
composite case by their common one-dimensional output space. -/
open scoped BigOperators
namespace M3NoConic
open M3Conductor M3Native
variable {K X Y Z:Type*} [Field K]
variable [AddCommGroup X] [Module K X] [Module.Finite K X]
variable [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
variable [AddCommGroup Z] [Module K Z] [Module.Finite K Z]

theorem rank_one_common_composite_zero
    (A:Fin 3→X→ₗ[K] Y) (F:Y→ₗ[K] Z)
    (hX:Module.finrank K X=2) (hY:Module.finrank K Y=2)
    (hli:LinearIndependent K A)
    (hA:∀ i,Module.finrank K (A i).range≤1)
    (hcomp:∀ i,F.comp (A i)=F.comp (A 0)) :
    F=0 := by
  classical
  by_contra hf
  let G:=F.comp (A 0)
  have hA0:∀ i,A i≠0 := hli.ne_zero
  have hFdim:0<Module.finrank K F.range := by
    by_contra! h
    exact hf (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega)))
  have hFmax:=Submodule.finrank_le F.ker
  have hFbudget:=LinearMap.finrank_range_add_finrank_ker F
  rw [hY] at hFbudget
  by_cases hFi:Function.Injective F
  · have hh:A 1=A 0:=LinearMap.ext (fun x=>hFi (LinearMap.congr_fun (hcomp 1) x))
    exact (by decide:(1:Fin 3)≠0) (hli.injective hh)
  have hFker:F.ker≠⊥:=fun he=>hFi (LinearMap.ker_eq_bot.mp he)
  have hFkerpos:0<Module.finrank K F.ker := by
    by_contra! hn
    exact hFker (Submodule.finrank_eq_zero.mp (by omega))
  have hFker1:Module.finrank K F.ker=1 := by omega
  by_cases hG:G=0
  · have hker:∀ i x,A i x∈F.ker := by
      intro i x
      apply LinearMap.mem_ker.mpr
      exact LinearMap.congr_fun ((hcomp i).trans hG) x
    let B:Fin 3→X→ₗ[K] F.ker:=fun i=>(A i).codRestrict F.ker (hker i)
    have hliB:LinearIndependent K B := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc
      have hh:(∑ i,c i • A i)=0 := by
        ext x
        have he:=LinearMap.congr_fun hc x
        exact congrArg Subtype.val he
      exact (Fintype.linearIndependent_iff.mp hli) c hh
    have hh:=hliB.fintype_card_le_finrank
    rw [Fintype.card_fin,Module.finrank_linearMap,hX,hFker1,mul_one] at hh
    omega
  · have hGdim:Module.finrank K G.range=1 := by
      have hpos:0<Module.finrank K G.range := by
        by_contra! hn
        exact hG (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega)))
      have he:G.range=(A 0).range.map F := by
        change (F.comp (A 0)).range=_
        rw [LinearMap.range_comp]
      rw [he] at hpos ⊢
      let f:=F.domRestrict (A 0).range
      have hfr:f.range=(A 0).range.map F := by
        ext z
        constructor
        · rintro ⟨x,rfl⟩; exact ⟨x.val,x.property,rfl⟩
        · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
      have hh:=LinearMap.finrank_range_add_finrank_ker f
      rw [hfr] at hh
      have hle:=hA 0
      omega
    have hker:∀ i,G.ker≤(A i).ker := by
      intro i x hx
      by_contra hn
      have hn':A i x≠0:=fun he=>hn (LinearMap.mem_ker.mpr he)
      have hs:K∙A i x=(A i).range := by
        apply Submodule.eq_of_le_of_finrank_le
        · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
          exact ⟨x,rfl⟩
        · rw [finrank_span_singleton hn']
          exact hA i
      have hFx:F (A i x)=0 := by
        have he := LinearMap.congr_fun (hcomp i) x
        exact he.trans (LinearMap.mem_ker.mp hx)
      have hz:G=0 := by
        ext y
        change F (A 0 y)=0
        rw [← show F (A i y)=F (A 0 y) from LinearMap.congr_fun (hcomp i) y]
        have hy:A i y∈K∙A i x:=by rw [hs]; exact ⟨y,rfl⟩
        obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hy
        rw [← hc,map_smul,hFx,smul_zero]
      exact hG hz
    let B:Fin 3→(X⧸G.ker)→ₗ[K] Y:=fun i=>G.ker.liftQ (A i) (hker i)
    have hliB:LinearIndependent K B := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc
      have hh:(∑ i,c i • A i)=0 := by
        ext x
        have he:=LinearMap.congr_fun hc (G.ker.mkQ x)
        simpa [B,LinearMap.sum_apply,LinearMap.smul_apply] using he
      exact (Fintype.linearIndependent_iff.mp hli) c hh
    have hdimQ:Module.finrank K (X⧸G.ker)=1:=G.quotKerEquivRange.finrank_eq.trans hGdim
    have hh:=hliB.fintype_card_le_finrank
    rw [Fintype.card_fin,Module.finrank_linearMap,hdimQ,hY] at hh
    omega

#print axioms rank_one_common_composite_zero
end M3NoConic
/- END ORIGINAL RankOneCommonComposition -/
/- BEGIN ORIGINAL FourNormalizedAxes -/
/-! A four-dimensional stationary source with a scalar coordinate
injective on every fibre splits into exactly four independent
rank-one axes. Normalize each with that common scalar equal to one. -/
open scoped BigOperators
namespace M3NoConic
open M3Conductor M3Native M3SharpPlane M3PlaneFilter
variable {K J Z:Type*} [Field K] [Fintype J] [DecidableEq K]
variable [AddCommGroup Z] [Module K Z] [Module.Finite K Z]

theorem normalized_four_stationary_axes
    (f:Z→ₗ[K] (J→K)) (hf:Function.Injective f)
    (t:J→K) (A:K→Z→ₗ[K] Z)
    (hAc:∀ l z,f (A l z)=fibreLin t l (f z))
    (hA:∑ l:{l//l∈Finset.univ.image t},Module.finrank K (A l.val).range=4)
    (σ:Z→ₗ[K] K)
    (hσ:∀ l∈Finset.univ.image t,∀ z,z∈(A l).range→σ z=0→z=0) :
    ∃ (l:Fin 4→K) (z:Fin 4→Z),Function.Injective l ∧
      (∀ i,l i∈Finset.univ.image t) ∧ LinearIndependent K z ∧
      (∀ i,z i∈(A (l i)).range) ∧ (∀ i,σ (z i)=1) ∧
      ∀ i j,t j≠l i→f (z i) j=0 := by
  classical
  let L:Finset K:=Finset.univ.image t
  let J₀:=L.filter fun l=>Module.finrank K (A l).range≠0
  have hdim (l:K) (hl:l∈L):Module.finrank K (A l).range≤1 := by
    let s:=σ.domRestrict (A l).range
    have hs:Function.Injective s := by
      apply LinearMap.ker_eq_bot.mp
      apply bot_unique
      rintro x hx
      change x=0
      exact Subtype.ext (hσ l hl x.val x.property (LinearMap.mem_ker.mp hx))
    have hh:=LinearMap.finrank_le_finrank_of_injective hs
    rw [Module.finrank_self] at hh
    exact hh
  have hsum:∑ l∈L,Module.finrank K (A l).range=4 := by
    change (∑ l∈L.attach,Module.finrank K (A l.val).range)=4 at hA
    exact (Finset.sum_attach L (fun l:K=>Module.finrank K (A l).range)).symm.trans hA
  have hJ₀:J₀.card=4 := by
    have he:∑ l∈L,Module.finrank K (A l).range=∑ l∈J₀,Module.finrank K (A l).range := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a ha hn
      by_contra hp
      exact hn (Finset.mem_filter.mpr ⟨ha,hp⟩)
    have he':∑ l∈J₀,Module.finrank K (A l).range=J₀.card := by
      calc
        _=∑ l∈J₀,(1:ℕ) := by
          apply Finset.sum_congr rfl
          intro l hl
          have hh:=hdim l (Finset.mem_filter.mp hl).1
          have hz:Module.finrank K (A l).range≠0:=(Finset.mem_filter.mp hl).2
          omega
        _=J₀.card:=by simp
    omega
  have hcard:Fintype.card {l//l∈J₀}=4:=by rw [Fintype.card_coe,hJ₀]
  let e:Fin 4≃{l//l∈J₀}:=(Fintype.equivFinOfCardEq hcard).symm
  let l:Fin 4→K:=fun i=>(e i).val
  have hl:Function.Injective l:=fun i j he=>e.injective (Subtype.ext he)
  have hz0(i:Fin 4):∃ z∈(A (l i)).range,σ z=1 := by
    have hn:(A (l i)).range≠⊥ := by
      intro hz
      have hh:Module.finrank K (A (l i)).range≠0:=(Finset.mem_filter.mp (e i).property).2
      rw [hz,finrank_bot] at hh
      exact hh rfl
    obtain ⟨z,hz,hz'⟩:=(Submodule.ne_bot_iff _).mp hn
    have hs:σ z≠0:=fun he=>hz' (hσ (l i) (Finset.mem_filter.mp (e i).property).1 z hz he)
    refine ⟨(σ z)⁻¹ • z,Submodule.smul_mem _ _ hz,?_⟩
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hs]
  choose z hz hsz using hz0
  have hsupport:∀ i j,t j≠l i→f (z i) j=0 := by
    intro i j hj
    obtain ⟨x,hx⟩:=hz i
    rw [← hx,hAc]
    simp [fibreLin,fibrePart,hj]
  have hli:LinearIndependent K z := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hzi:z i≠0:=by intro he; simpa [he] using hsz i
    have hfi:f (z i)≠0:=fun he=>hzi (hf (he.trans (map_zero f).symm))
    obtain ⟨j,hj⟩:=Function.ne_iff.mp hfi
    have ht:t j=l i:=by by_contra hn; exact hj (hsupport i j hn)
    have hh:=congrFun (congrArg f hc) j
    rw [map_sum,map_zero] at hh
    simp_rw [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
    rw [Finset.sum_eq_single i] at hh
    · exact (mul_eq_zero.mp hh).resolve_right hj
    · intro k hk hki
      have htk:t j≠l k:=fun he=>hki (hl (he.symm.trans ht))
      rw [hsupport k j htk,mul_zero]
    · simp
  exact ⟨l,z,hl,fun i=>(Finset.mem_filter.mp (e i).property).1,hli,hz,hsz,hsupport⟩

#print axioms normalized_four_stationary_axes
end M3NoConic
/- END ORIGINAL FourNormalizedAxes -/
/- BEGIN ORIGINAL MixedGroupRank -/

/-! Local mixed-normal fibre geometry. Supported top tests have rank
at most one because their output bank is contained in the five-label
span plus a three-dimensional stationary group, and already contains
the full fixed rowpoint. If the remaining skew coordinate vanishes,
the literal group alone would carry a full physical rowpoint although
its own projector has image dimension at most one on that rowpoint. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3SharpPlane
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]

theorem stationary_top_literal_rank_one
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (hG:Module.finrank K (activeU T.rotate.rotate G)≤5)
    (hJ:Module.finrank K (activeU T.rotate.rotate J)≤3)
    (p:Fin 3→K) (hp:p≠0)
    (hpoint:rowOnlyBank (K∙p)≤activeU T.rotate.rotate G)
    (H R:Submodule K (Fin 3→K)) (hRdisj:(K∙p)⊓R=⊥)
    (C:Matrix (Fin 3) (Fin 3) K) (hC:C∈doubleBank H R)
    (hsupport:∀ i∉G∪J,T.alpha C i=0) :
    Module.finrank K C.transpose.mulVecLin.range≤1 := by
  have hrange:C.transpose.mulVecLin.range≤R := by
    rintro z ⟨x,rfl⟩
    simpa [rowApply,Matrix.mulVecLin_apply,Matrix.mulVec,Matrix.vecMul,dotProduct,mul_comm] using
      rowApply_mem_rowBank H R C hC x
  have hdisj:(K∙p)⊓C.transpose.mulVecLin.range=⊥ := by
    apply bot_unique
    calc
      _≤(K∙p)⊓R := inf_le_inf_left _ hrange
      _=⊥:=hRdisj
  have he:activeU T.rotate.rotate (G∪J)=activeU T.rotate.rotate G⊔activeU T.rotate.rotate J:=
    labelSpan_union (K:=K) T.W G J
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (activeU T.rotate.rotate G) (activeU T.rotate.rotate J)
  rw [← he] at hdim
  have hle:rowOnlyBank (K∙p)≤activeV T.rotate (G∪J) := by
    change rowOnlyBank (K∙p)≤activeU T.rotate.rotate (G∪J)
    rw [he]
    exact hpoint.trans le_sup_left
  have hh:=rowbank_fixed_point_rank_budget h.rotate (G∪J) C hsupport p hp hle hdisj
  change Fintype.card (Fin 3)+Fintype.card (Fin 3)*Module.finrank K C.transpose.mulVecLin.range≤
    Module.finrank K (activeU T.rotate.rotate (G∪J)) at hh
  rw [Fintype.card_fin] at hh
  omega

theorem stationary_group_no_nonzero_test
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (J:Finset I) (P:Matrix (Fin 3) (Fin 3) K→ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (hP:∀ i∈J,P (T.W i)=T.W i)
    (hPrank:∀ a:Fin 3→K,Module.finrank K ((rowOnlyBank (P:=Fin 3) (K∙a)).map P)≤1)
    (C:Matrix (Fin 3) (Fin 3) K) (hC:∀ i∉J,T.alpha C i=0) :
    C=0 := by
  classical
  by_contra hn
  obtain ⟨i,hi⟩:=Function.ne_iff.mp (show (fun i=>C i)≠0 from hn)
  let a:Fin 3→K:=C i
  have ha:a≠0:=hi
  let L:=rowOnlyBank (P:=Fin 3) (K∙a)
  have hid:∀ M∈L,P M=M := by
    intro M hM
    obtain ⟨s,rfl⟩:=rowBank_outer a M hM
    let B:=Matrix.vecMulVec s (Pi.single i (1:K))
    have hBA:B*C=Matrix.vecMulVec s a := by
      ext k j
      simp [B,a,Matrix.mul_apply,Matrix.vecMulVec_apply,Pi.single_apply,← mul_assoc,mul_ite]
    have hh:=h.mul_eq C B
    rw [hBA] at hh
    have hh' := congrArg P hh
    rw [map_sum] at hh'
    simp_rw [map_smul] at hh'
    have hsum:(∑ k,(T.alpha C k*T.beta B k) • P (T.W k))=
        ∑ k,(T.alpha C k*T.beta B k) • T.W k := by
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hJ:k∈J
      · rw [hP k hJ]
      · rw [hC k hJ,zero_mul,zero_smul,zero_smul]
    rw [hsum,hh] at hh'
    exact hh'.symm
  have hle:L≤L.map P := fun M hM=>⟨M,hM,hid M hM⟩
  have hd:=Submodule.finrank_mono hle
  have h1:=hPrank a
  change Module.finrank K (L.map P)≤1 at h1
  change Module.finrank K (rowOnlyBank (P:=Fin 3) (K∙a))≤Module.finrank K (L.map P) at hd
  rw [rowOnlyBank_finrank,Fintype.card_fin,finrank_span_singleton ha,mul_one] at hd
  exact False.elim (by omega)

#print axioms stationary_top_literal_rank_one
#print axioms stationary_group_no_nonzero_test
end M3NoConic
/- END ORIGINAL MixedGroupRank -/
/- BEGIN ORIGINAL Plane8OutputProjectors -/
/-! Full output-bank stationary projectors and their physical rank-one
dependence on the outside probe. Reuses the already proved plane8
exterior code under cyclic rotation; no new rank or incidence premise. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3SharpPlane
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]

theorem exterior_full_native_synthesis
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (J:Finset I) (r q:Fin 3→K) (hq:dotProduct r q=1)
    (hz:∀ i∉J,wRow T r i=0)
    (s a:Fin 3→K) :
    bankMap (fun i:{i//i∈J}=>T.U i.val)
      (diagLin (fun i:{i//i∈J}=>dotProduct (wRow T r i.val) s)
        (betaRestrict T J (Matrix.vecMulVec q a)))=Matrix.vecMulVec s a := by
  classical
  have hn:=h.mul_cycleCB (Matrix.vecMulVec s r) (Matrix.vecMulVec q a)
  rw [Matrix.vecMulVec_mul_vecMulVec,hq,one_smul] at hn
  change (∑ i:{i//i∈J},(dotProduct (wRow T r i.val) s*T.beta (Matrix.vecMulVec q a) i.val) • T.U i.val)=_
  have hsum:(∑ i:{i//i∈J},(dotProduct (wRow T r i.val) s*T.beta (Matrix.vecMulVec q a) i.val) • T.U i.val)=
      ∑ i∈J,(dotProduct (wRow T r i) s*T.beta (Matrix.vecMulVec q a) i) • T.U i :=
    (Finset.sum_subtype J (fun _=>Iff.rfl) (fun i:I=>(dotProduct (wRow T r i) s*T.beta (Matrix.vecMulVec q a) i) • T.U i)).symm
  rw [hsum]
  calc
    _ = ∑ i,(T.beta (Matrix.vecMulVec q a) i*T.gamma (Matrix.vecMulVec s r) i) • T.U i := by
      symm
      rw [← Finset.sum_subset (Finset.subset_univ J) (fun i _ hi=>by
        rw [gamma_outer_wRow,hz i hi,zero_dotProduct,mul_zero,zero_smul])]
      apply Finset.sum_congr rfl
      intro i hi
      rw [gamma_outer_wRow,mul_comm]
    _ = _ := hn

theorem plane8_full_output_projectors
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (J:Finset I) (r:Fin 3→K) (hr:r≠0)
    (h8:(Finset.univ\J).card=8)
    (hz:∀ i∉J,wRow T r i=0) (hn:∀ i∈J,wRow T r i≠0) :
    ∃ (x y:Fin 3→K) (t:{i//i∈J}→K)
      (P:K→Matrix (Fin 3) (Fin 3) K→ₗ[K] Matrix (Fin 3) (Fin 3) K),
      (∀ i,t i=dotProduct (wRow T r i.val) y/dotProduct (wRow T r i.val) x) ∧
      (∀ i:{i//i∈J},dotProduct (wRow T r i.val) x≠0) ∧
      (∀ l v,v∈(exteriorBeta T r J).range→fibreLin t l v∈(exteriorBeta T r J).range) ∧
      (∀ M,∑ l∈Finset.univ.image t,P l M=M) ∧
      (∀ l v,P l (bankMap (fun i:{i//i∈J}=>T.U i.val) v)=
        bankMap (fun i:{i//i∈J}=>T.U i.val) (fibreLin t l v)) ∧
      (∀ j:{i//i∈J},∀ s a:Fin 3→K,
        P (t j) (Matrix.vecMulVec s a)=
        (dotProduct (wRow T r j.val) s/dotProduct (wRow T r j.val) x) • P (t j) (Matrix.vecMulVec x a)) := by
  classical
  let w:=bankMap (K:=K) (fun i:{i//i∈J}=>T.U i.val)
  let D:=(exteriorBeta T r J).range
  let p:{i//i∈J}→(Fin 3→K)→ₗ[K] K:=fun i=>dotLin (wRow T r i.val)
  have hp:∀ i,p i≠0:=fun i he=>hn i.val i.property (dotLin_injective (by simpa using he))
  have hD4:=exterior_plane8_code_rank h (by simp) (by simp) (by simp) hI r hr J h8 hz hn
  have hJ:J.card=13 := by
    rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,hI] at h8
    have hh:=Finset.card_le_univ J
    rw [hI] at hh
    omega
  have hm:Module.finrank K D+Fintype.card (Fin 3)*Fintype.card (Fin 3)=J.card := by
    simp [D,hD4,hJ]
  have hD:∀ s,(∀ i,p i s≠0)→D.map (diagLin (fun i=>p i s))=w.ker := by
    intro s hs
    have he:=probe_eq_relations_of_mass h r hr J hz s (fun i hi=>by
      rw [gamma_outer_wRow]
      exact hs ⟨i,hi⟩) hm
    change probeCode T r J s=w.ker at he
    rw [probeCode,weightMap_eq_diagLin] at he
    simpa [D,p,dotLin,gamma_outer_wRow] using he
  obtain ⟨x,y,hx,hy,hsep,hDc,hker⟩:=stationary_kernel_fibre_closed p hp w D hD
  let t:{i//i∈J}→K:=fun i=>p i y/p i x
  have hw:Function.Surjective w:=by
    apply LinearMap.range_eq_top.mp
    rw [bankMap_range]
    exact exterior_U_top h r hr J hz
  obtain ⟨P,hP,_,_,hsum⟩:=stationary_projectors w hw t hker
  refine ⟨x,y,t,P,fun i=>rfl,hx,hDc,hsum,hP,?_⟩
  obtain ⟨k,hk⟩:=M3Pointcap.exists_nonzero_coord hr
  let q:Fin 3→K:=Pi.single k ((r k)⁻¹)
  have hq:dotProduct r q=1 := by simp [q,dotProduct,Pi.single_apply,hk]
  intro j s a
  let v:=betaRestrict T J (Matrix.vecMulVec q a)
  rw [← exterior_full_native_synthesis h J r q hq hz s a,
      ← exterior_full_native_synthesis h J r q hq hz x a]
  change P (t j) (w (diagLin (fun i=>p i s) v))=(p j s/p j x) • P (t j) (w (diagLin (fun i=>p i x) v))
  rw [hP,hP]
  exact fibre_mask_factor p x y hx hsep w j s v

#print axioms exterior_full_native_synthesis
#print axioms plane8_full_output_projectors
end M3NoConic
/- END ORIGINAL Plane8OutputProjectors -/
/- BEGIN ORIGINAL OutputFibreBounds -/

/-! A stationary full output projector depends on a single physical
probe on each fixed rowline. Its entire range has dimension at most
three, and its image on a full rowpoint has dimension at most one. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3SharpPlane
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I] [DecidableEq K]

theorem stationary_literal_projector
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (J:Finset I)
    (t:{i//i∈J}→K) (P:K→Matrix (Fin 3) (Fin 3) K→ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (hP:∀ l v,P l (bankMap (fun i:{i//i∈J}=>T.U i.val) v)=
      bankMap (fun i:{i//i∈J}=>T.U i.val) (fibreLin t l v))
    (l:K) (i:{i//i∈J}) :
    P l (T.U i.val)=if t i=l then T.U i.val else 0 := by
  classical
  have he:bankMap (fun j:{i//i∈J}=>T.U j.val) (Pi.single i (1:K))=T.U i.val := by
    change (∑ j:{i//i∈J},(Pi.single i (1:K) : {i//i∈J}→K) j • T.U j.val)=_
    simp [Pi.single_apply,ite_smul]
  rw [← he,hP]
  by_cases hi:t i=l
  · have hh:fibreLin t l (Pi.single i (1:K))=Pi.single i 1 := by
      apply fibrePart_eq
      intro j hj
      have hji:j≠i:=fun he=>hj (he.symm ▸ hi)
      simp [Pi.single_apply,hji]
    rw [hh,if_pos hi]
  · have hh:fibreLin t l (Pi.single i (1:K))=0 := by
      funext j
      by_cases hj:t j=l
      · have hji:j≠i:=fun he=>hi (he ▸ hj)
        simp [fibreLin,fibrePart,hj,Pi.single_apply,hji]
      · simp [fibreLin,fibrePart,hj]
    rw [hh,map_zero,if_neg hi]

theorem outer_rows_linear_map
    (x:Fin 3→K) :
    ∃ F:(Fin 3→K)→ₗ[K] Matrix (Fin 3) (Fin 3) K,∀ a,F a=Matrix.vecMulVec x a := by
  refine ⟨{ toFun:=Matrix.vecMulVec x
            map_add' := by intro a b; ext p q; simp [Matrix.vecMulVec_apply,mul_add]
            map_smul' := by intro c a; ext p q; simp [Matrix.vecMulVec_apply,mul_left_comm,mul_comm,mul_assoc]},fun _=>rfl⟩

theorem stationary_full_projection_rank
    (P:Matrix (Fin 3) (Fin 3) K→ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (x b:Fin 3→K) (hb:dotProduct b x≠0)
    (hP:∀ s a:Fin 3→K,P (Matrix.vecMulVec s a)=
      (dotProduct b s/dotProduct b x) • P (Matrix.vecMulVec x a)) :
    Module.finrank K P.range≤3 := by
  obtain ⟨F,hF⟩:=outer_rows_linear_map x
  have hle:P.range≤(P.comp F).range := by
    rintro M ⟨N,rfl⟩
    have he:N=∑ j:Fin 3,Matrix.vecMulVec (fun i=>N i j) (Pi.single j (1:K)) := by
      ext p q
      simp [Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.single_apply,mul_ite]
    rw [he,map_sum]
    apply Submodule.sum_mem
    intro j hj
    rw [hP]
    exact Submodule.smul_mem _ _ ⟨Pi.single j 1,by simp [hF]⟩
  have hdim:=Submodule.finrank_mono hle
  have hmax:=LinearMap.finrank_range_le (P.comp F)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hmax
  omega

theorem stationary_row_point_projection_rank
    (P:Matrix (Fin 3) (Fin 3) K→ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (x b a:Fin 3→K) (hb:dotProduct b x≠0)
    (hP:∀ s a:Fin 3→K,P (Matrix.vecMulVec s a)=
      (dotProduct b s/dotProduct b x) • P (Matrix.vecMulVec x a)) :
    Module.finrank K ((rowOnlyBank (P:=Fin 3) (K∙a)).map P)≤1 := by
  have hle:(rowOnlyBank (P:=Fin 3) (K∙a)).map P≤K∙(P (Matrix.vecMulVec x a)) := by
    rintro M ⟨N,hN,rfl⟩
    obtain ⟨s,rfl⟩:=rowBank_outer a N hN
    rw [hP s a]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have hh:=Submodule.finrank_mono hle
  by_cases he:P (Matrix.vecMulVec x a)=0
  · rw [he,Submodule.span_zero_singleton,finrank_bot] at hh
    omega
  · rw [finrank_span_singleton he] at hh
    exact hh

theorem stationary_fibre_activeU_rank
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (J:Finset I)
    (t:{i//i∈J}→K) (P:K→Matrix (Fin 3) (Fin 3) K→ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (hP:∀ l v,P l (bankMap (fun i:{i//i∈J}=>T.U i.val) v)=
      bankMap (fun i:{i//i∈J}=>T.U i.val) (fibreLin t l v))
    (l:K) (h3:Module.finrank K (P l).range≤3) :
    Module.finrank K (activeU T (groupLabels J t l))≤3 := by
  have hle:activeU T (groupLabels J t l)≤(P l).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let j:{i//i∈J}:=⟨i.val,groupLabels_subset J t l i.property⟩
    have ht:t j=l:=(groupLabels_mem_iff J t l j).mp i.property
    have he:=stationary_literal_projector T J t P hP l j
    rw [if_pos ht] at he
    exact ⟨T.U i.val,he⟩
  exact (Submodule.finrank_mono hle).trans h3

#print axioms stationary_literal_projector
#print axioms outer_rows_linear_map
#print axioms stationary_full_projection_rank
#print axioms stationary_row_point_projection_rank
#print axioms stationary_fibre_activeU_rank
end M3NoConic
/- END ORIGINAL OutputFibreBounds -/
