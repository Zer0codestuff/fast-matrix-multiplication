import DyadGauge

/-! Finite rank-one locus bound in the explicit diagonal/ones chart.
The selected five independent dyads span the five-bank, and all other
candidate points are represented by the offdiagonal pencil. -/
open scoped Matrix BigOperators
namespace M3Integration
open Module
variable {K J:Type*} [Field K] [IsAlgClosed K] [Fintype J] [DecidableEq J]

def diagUnit (p:Fin 3) : MatThree K :=
  Matrix.vecMulVec (Pi.single p (1:K)) (Pi.single p (1:K))

theorem diagUnit_apply (p i j:Fin 3) :
    diagUnit (K:=K) p i j=if i=p ∧ j=p then 1 else 0 := by
  by_cases hi:i=p <;> by_cases hj:j=p <;> simp [diagUnit,Matrix.vecMulVec_apply,Pi.single_apply,hi,hj]

theorem diagonal_decomp (M:MatThree K) (h:∀ i j,i≠j→M i j=0) :
    M=∑ p:Fin 3,M p p • diagUnit p := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,diagUnit_apply]
  by_cases hij:i=j
  · subst j
    simp
  · rw [h i j hij]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    by_cases hi:i=p
    · have hj:j≠p := fun he=>hij (hi.trans he.symm)
      simp [hj]
    · simp [hi]

theorem sum_five {X:Type*} [AddCommMonoid X] (f:Fin 5→X) :
    (∑ i,f i)=f 0+f 1+f 2+f 3+f 4 := by
  classical
  have he : (Finset.univ:Finset (Fin 5))={0,1,2,3,4} := by decide
  rw [he]
  simp [add_assoc]

theorem normalized_chart_pencil_if_seven
    (W:Submodule K (MatThree K)) (hW:Module.finrank K W=5)
    (a b:J→Fin 3→K) (hw:∀ j,Matrix.vecMulVec (a j) (b j)∈W)
    (f:Fin 5→J) (hf:Function.Injective f)
    (c:Fin 3→K) (hc:∀ p,c p≠0)
    (hdiag:∀ p:Fin 3,Matrix.vecMulVec (a (f (Fin.castLE (by decide:3≤5) p)))
      (b (f (Fin.castLE (by decide:3≤5) p)))=c p • diagUnit p)
    (hones:Matrix.vecMulVec (a (f 3)) (b (f 3))=Matrix.vecMulVec 1 1)
    (hli:LinearIndependent K (fun z=>Matrix.vecMulVec (a (f z)) (b (f z))))
    (hdistinct:∀ j k,j≠k→Matrix.vecMulVec (a k) (b k)∉K∙Matrix.vecMulVec (a j) (b j))
    (hnz:∀ j, (∀ p:Fin 3,j≠f (Fin.castLE (by decide:3≤5) p))→
      ∀ p q:Fin 3,p≠q→a j p*b j q≠0)
    (hcount:7≤Fintype.card J) :
    (∀ M:MatThree K,(∀ i j,i≠j→M i j=0)→M∈W) ∧
    (∀ l m,offPencil (a (f 4)) (b (f 4)) l m∈W) ∧
    (∀ l m,cycleDifference (offPencil (a (f 4)) (b (f 4)) l m)=0) ∧
    (∀ l m:K,(∀ i j:Fin 3,i≠j→ offPencil (a (f 4)) (b (f 4)) l m i j=0)→l=0 ∧ m=0) := by
  classical
  let w:J→MatThree K:=fun j=>Matrix.vecMulVec (a j) (b j)
  let x:=a (f 4)
  let y:=b (f 4)
  have hspan : Submodule.span K (Set.range fun z=>w (f z))=W := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨z,rfl⟩
      exact hw (f z)
    · rw [hW,finrank_span_eq_card hli,Fintype.card_fin]
  have hdiagW (p:Fin 3):diagUnit (K:=K) p∈W := by
    have hh:=hw (f (Fin.castLE (by decide:3≤5) p))
    rw [hdiag p] at hh
    have hh':=(W.smul_mem (c p)⁻¹ hh)
    rw [smul_smul,inv_mul_cancel₀ (hc p),one_smul] at hh'
    exact hh'
  have hD (M:MatThree K) (h:∀ i j,i≠j→M i j=0):M∈W := by
    rw [diagonal_decomp M h]
    exact Submodule.sum_mem _ (fun p _=>W.smul_mem _ (hdiagW p))
  have hP_eq (l m:K):offPencil x y l m=l • Matrix.vecMulVec (1:Fin 3→K) 1+m • Matrix.vecMulVec x y := by
    ext i j
    simp [offPencil,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  have hP (l m:K):offPencil x y l m∈W := by
    rw [hP_eq]
    exact W.add_mem (W.smul_mem _ (hones ▸ hw (f 3))) (W.smul_mem _ (hw (f 4)))
  have hoffIndep (l m:K) (h:∀ i j,i≠j→ offPencil x y l m i j=0):l=0 ∧ m=0 := by
    let z:Fin 5→K:=![ -(offPencil x y l m 0 0)/(c 0),-(offPencil x y l m 1 1)/(c 1),
      -(offPencil x y l m 2 2)/(c 2),l,m ]
    have hw0:w (f 0)=c 0 • diagUnit 0:=hdiag 0
    have hw1:w (f 1)=c 1 • diagUnit 1:=hdiag 1
    have hw2:w (f 2)=c 2 • diagUnit 2:=hdiag 2
    have hw3:w (f 3)=Matrix.vecMulVec 1 1:=hones
    have hw4:w (f 4)=Matrix.vecMulVec x y:=rfl
    have hd0 : z 0 • w (f 0)=-(offPencil x y l m 0 0) • diagUnit 0 := by
      rw [hw0,smul_smul]
      change (-(offPencil x y l m 0 0)/(c 0)*c 0) • diagUnit 0=_
      rw [div_mul_cancel₀ _ (hc 0)]
    have hd1 : z 1 • w (f 1)=-(offPencil x y l m 1 1) • diagUnit 1 := by
      rw [hw1,smul_smul]
      change (-(offPencil x y l m 1 1)/(c 1)*c 1) • diagUnit 1=_
      rw [div_mul_cancel₀ _ (hc 1)]
    have hd2 : z 2 • w (f 2)=-(offPencil x y l m 2 2) • diagUnit 2 := by
      rw [hw2,smul_smul]
      change (-(offPencil x y l m 2 2)/(c 2)*c 2) • diagUnit 2=_
      rw [div_mul_cancel₀ _ (hc 2)]
    have he : ∑ t:Fin 5,z t • w (f t)=0 := by
      have hdec:=diagonal_decomp (offPencil x y l m) h
      rw [Fin.sum_univ_three] at hdec
      rw [sum_five,hd0,hd1,hd2,hw3,hw4]
      change -(offPencil x y l m 0 0) • diagUnit 0+
          -(offPencil x y l m 1 1) • diagUnit 1+
          -(offPencil x y l m 2 2) • diagUnit 2+
          l • Matrix.vecMulVec 1 1+m • Matrix.vecMulVec x y=0
      rw [neg_smul,neg_smul,neg_smul]
      calc
        _ = -(offPencil x y l m 0 0 • diagUnit 0+
              offPencil x y l m 1 1 • diagUnit 1+
              offPencil x y l m 2 2 • diagUnit 2)+
             (l • Matrix.vecMulVec 1 1+m • Matrix.vecMulVec x y) := by abel
        _ = 0 := by rw [←hdec,←hP_eq,neg_add_cancel]
    have hz:=Fintype.linearIndependent_iff.mp hli z he
    exact ⟨hz 3,hz 4⟩
  let A:Finset J:=Finset.univ.image (fun p:Fin 3=>f (Fin.castLE (by decide:3≤5) p))
  have hA:A.card=3 := by
    change (Finset.univ.image (fun p:Fin 3=>f (Fin.castLE (by decide:3≤5) p))).card=3
    have he:Function.Injective (fun p:Fin 3=>f (Fin.castLE (by decide:3≤5) p)) := hf.comp (Fin.castLEEmb (by decide:3≤5)).injective
    rw [Finset.card_image_of_injective _ he]
    simp
  let H:=Finset.univ \ A
  have hAH (j:{j // j∈H}) (p:Fin 3):j.val≠f (Fin.castLE (by decide:3≤5) p) := by
    intro he
    exact (Finset.mem_sdiff.mp j.property).2 (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,he.symm⟩)
  have hoff (j:{j // j∈H}) : ∃ l m:K,(l≠0 ∨ m≠0) ∧
      ∀ i k,i≠k→a j.val i*b j.val k=offPencil x y l m i k := by
    have hh:=hw j.val
    change w j.val∈W at hh
    rw [←hspan] at hh
    obtain ⟨z,hz⟩:=(Submodule.mem_span_range_iff_exists_fun K).mp hh
    have hentry (i k:Fin 3) (hik:i≠k):a j.val i*b j.val k=
        offPencil x y (z 3) (z 4) i k := by
      have hw0:w (f 0)=c 0 • diagUnit 0:=hdiag 0
      have hw1:w (f 1)=c 1 • diagUnit 1:=hdiag 1
      have hw2:w (f 2)=c 2 • diagUnit 2:=hdiag 2
      have hw3:w (f 3)=Matrix.vecMulVec 1 1:=hones
      have hw4:w (f 4)=Matrix.vecMulVec x y:=rfl
      rw [sum_five,hw0,hw1,hw2,hw3,hw4] at hz
      have hh:=congrFun (congrFun hz i) k
      have hd (p:Fin 3):diagUnit (K:=K) p i k=0 := by
        rw [diagUnit_apply,if_neg (fun h=>hik (h.1.trans h.2.symm))]
      change z 0*(c 0*diagUnit 0 i k)+z 1*(c 1*diagUnit 1 i k)+
        z 2*(c 2*diagUnit 2 i k)+z 3*(1*1)+z 4*(x i*y k)=a j.val i*b j.val k at hh
      rw [hd 0,hd 1,hd 2,mul_zero,mul_zero,mul_zero,mul_zero,mul_zero,mul_zero,
        zero_add,zero_add,zero_add,mul_one,mul_one] at hh
      change a j.val i*b j.val k=z 3+z 4*x i*y k
      rw [←hh]
      ring
    refine ⟨z 3,z 4,?_,hentry⟩
    by_contra! hh
    have he:=hentry 0 1 (by decide)
    rw [hh.1,hh.2] at he
    exact hnz j.val (hAH j) 0 1 (by decide) (by simpa [offPencil] using he)
  choose l m hpar hoff using hoff
  have hH:Fintype.card {j // j∈H}≥4 := by
    rw [Fintype.card_coe]
    have he:H.card=Fintype.card J-3 := by
      simp [H,Finset.card_sdiff,hA]
    rw [he]
    omega
  have hcycle:=offPencil_four_forces_identity x y (fun j:{j // j∈H}=>a j.val) (fun j:{j // j∈H}=>b j.val)
    l m hH hpar hoff (fun j i k hik=>hnz j.val (hAH j) i k hik)
    (fun j k hjk=>hdistinct j.val k.val (fun he=>hjk (Subtype.ext he)))
  exact ⟨hD,hP,hcycle,hoffIndep⟩


theorem normalized_bank_rankone_finite_bound
    (W:Submodule K (MatThree K)) (hW:Module.finrank K W=5)
    (a b:J→Fin 3→K) (hw:∀ j,Matrix.vecMulVec (a j) (b j)∈W)
    (f:Fin 5→J) (hf:Function.Injective f)
    (c:Fin 3→K) (hc:∀ p,c p≠0)
    (hdiag:∀ p:Fin 3,Matrix.vecMulVec (a (f (Fin.castLE (by decide:3≤5) p)))
      (b (f (Fin.castLE (by decide:3≤5) p)))=c p • diagUnit p)
    (hones:Matrix.vecMulVec (a (f 3)) (b (f 3))=Matrix.vecMulVec 1 1)
    (hli:LinearIndependent K (fun z=>Matrix.vecMulVec (a (f z)) (b (f z))))
    (hdistinct:∀ j k,j≠k→Matrix.vecMulVec (a k) (b k)∉K∙Matrix.vecMulVec (a j) (b j))
    (hnz:∀ j, (∀ p:Fin 3,j≠f (Fin.castLE (by decide:3≤5) p))→
      ∀ p q:Fin 3,p≠q→a j p*b j q≠0)
    (hfinite:(rankOneLines W).Finite) :
    Fintype.card J≤6 := by
  by_contra hn
  obtain ⟨hD,hP,hC,hI⟩:=normalized_chart_pencil_if_seven W hW a b hw f hf c hc hdiag hones hli hdistinct hnz (by omega)
  exact normalizedBank_infiniteRankOneLines W hD (a (f 4)) (b (f 4)) hP hC hI hfinite

#print axioms normalized_chart_pencil_if_seven
#print axioms normalized_bank_rankone_finite_bound
end M3Integration
