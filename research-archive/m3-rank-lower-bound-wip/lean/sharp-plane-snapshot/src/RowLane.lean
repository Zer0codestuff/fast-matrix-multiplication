import GroupNative

/-! A projected native row lane forces a full column bank of A
coefficients, with dimension three times its projected lane rank. -/
open scoped BigOperators Matrix
namespace M3SharpPlane
open M3Foundation M3Conductor M3Native
variable {K P Q S I Y:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]
variable [AddCommGroup Y] [Module K Y]

noncomputable def dualAxis (L:(P→K)→ₗ[K] Y) :
    Module.Dual K Y→ₗ[K] (P→K) := by
  classical
  exact
    { toFun := fun g p=>g (L (Pi.single p 1))
      map_add' := by intro f g; rfl
      map_smul' := by intro a f; rfl }

theorem dualAxis_dot (L:(P→K)→ₗ[K] Y) (g:Module.Dual K Y) (h:P→K) :
    dotProduct (dualAxis L g) h=g (L h) := by
  classical
  have he : (∑ p,h p • (Pi.single p (1:K):P→K))=h := by
    funext p
    simp [Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  conv_rhs => rw [←he,map_sum,map_sum]
  simp only [dotProduct,map_smul,smul_eq_mul]
  congr 1
  funext p
  change g (L (Pi.single p 1))*h p=h p*g (L (Pi.single p 1))
  ring

theorem dualAxis_comp_dot (L:(P→K)→ₗ[K] Y) :
    dotLin.comp (dualAxis L)=L.dualMap := by
  ext g h
  exact dualAxis_dot L g h

theorem dualAxis_finrank [Module.Finite K Y] (L:(P→K)→ₗ[K] Y) :
    Module.finrank K (dualAxis L).range=Module.finrank K L.range := by
  have hh := (Submodule.equivMapOfInjective _ dotLin_injective (dualAxis L).range).finrank_eq
  rw [←LinearMap.range_comp,dualAxis_comp_dot,LinearMap.finrank_range_dualMap_eq_finrank_range] at hh
  exact hh

def rowLaneMap (s:S→K) (a b:P→K) : (P→K)→ₗ[K] PlaneOutputSpace K S :=
  (planeOutput a b).comp (outerColumnLin s)

theorem rowLane_output (s:S→K) (a b:P→K) (h:Q→K) (A:Matrix Q P K) :
    planeOutput a b ((outerRightLin h s)*A)=rowLaneMap s a b (rowApply h A) := by
  change planeOutput a b ((outerRightLin h s)*A) = planeOutput a b (outerColumnLin s (rowApply h A))
  apply congrArg (planeOutput a b)
  ext j p
  change ∑ q,(s j*h q)*A q p=s j*∑ q,h q*A q p
  simp_rw [Finset.mul_sum,mul_assoc]

theorem rowLaneMap_apply (s:S→K) (a b:P→K) (h:P→K) :
    rowLaneMap s a b h = (dotProduct h a • s,dotProduct h b • s) := by
  apply Prod.ext
  · funext j
    change (∑ p,s j*h p*a p)=dotProduct h a*s j
    simp_rw [mul_assoc,←Finset.mul_sum]
    change s j*dotProduct h a=dotProduct h a*s j
    ring
  · funext j
    change (∑ p,s j*h p*b p)=dotProduct h b*s j
    simp_rw [mul_assoc,←Finset.mul_sum]
    change s j*dotProduct h b=dotProduct h b*s j
    ring

theorem rowLaneMap_finrank_two (s:S→K) (hs0:s≠0) (a b:P→K)
    (hli:LinearIndependent K (![a,b]:Fin 2→P→K)) :
    Module.finrank K (rowLaneMap s a b).range=2 := by
  obtain ⟨ap,bp,hpa,hpb,hqa,hqb⟩ := dual_pair a b hli
  let f : (P→K)→ₗ[K] K×K := (dotLin a).prod (dotLin b)
  have hf : Function.Surjective f := by
    intro v
    refine ⟨v.1 • ap+v.2 • bp,?_⟩
    apply Prod.ext
    · change dotProduct a (v.1 • ap+v.2 • bp)=v.1
      rw [dotProduct_comm]
      simp [add_dotProduct,smul_dotProduct,hpa,hqa]
    · change dotProduct b (v.1 • ap+v.2 • bp)=v.2
      rw [dotProduct_comm]
      simp [add_dotProduct,smul_dotProduct,hpb,hqb]
  let g : K×K→ₗ[K] PlaneOutputSpace K S :=
    { toFun := fun v=>(v.1 • s,v.2 • s)
      map_add' := by intro v w; ext j <;> simp [add_mul]
      map_smul' := by intro c v; ext j <;> simp [smul_smul] }
  have hg : Function.Injective g := by
    obtain ⟨j,hj⟩ := M3Pointcap.exists_nonzero_coord hs0
    intro u v he
    apply Prod.ext
    · exact mul_right_cancel₀ hj (congrFun (congrArg Prod.fst he) j)
    · exact mul_right_cancel₀ hj (congrFun (congrArg Prod.snd he) j)
  have he : rowLaneMap s a b=g.comp f := by
    apply LinearMap.ext
    intro h
    rw [rowLaneMap_apply]
    change (dotProduct h a • s,dotProduct h b • s) =
      (dotProduct a h • s,dotProduct b h • s)
    rw [dotProduct_comm h a,dotProduct_comm h b]
  rw [he,LinearMap.range_comp,LinearMap.range_eq_top.mpr hf,Submodule.map_top,
    LinearMap.finrank_range_of_inj hg,Module.finrank_prod,Module.finrank_self]

theorem rowLaneMap_zero_ann (s:S→K) (a b k:P→K)
    (hka:dotProduct k a=0) (hkb:dotProduct k b=0) :
    rowLaneMap s a b k=0 := by
  rw [rowLaneMap_apply,hka,hkb]
  simp

/-- The native projected row-lane identity realizes the entire
coefficient bank of the dual image in the actual literal U span. -/
theorem projected_lane_bank_le
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (G:Finset I) (a b:P→K) (t:Outside G→K) (l:K)
    (f:PlaneOutputSpace K S→ₗ[K] PlaneOutputSpace K S)
    (hf:isFibreProjector T G a b t l f)
    (s:S→K) (hG:∀ i∈G,∀ h:Q→K,T.beta (outerRightLin h s) i=0) :
    columnBank (Q:=Q) (dualAxis (f.comp (rowLaneMap s a b))).range ≤
      activeU T (fibreLabels G t l) := by
  classical
  let L:=f.comp (rowLaneMap s a b)
  have houter (v:P→K) (hv:v∈(dualAxis L).range) (h:Q→K) :
      outerRightLin h v∈activeU T (fibreLabels G t l) := by
    obtain ⟨g,rfl⟩ := hv
    have he : outerRightLin h (dualAxis L g)=
        ∑ i∈fibreLabels G t l,
          (T.beta (outerRightLin h s) i*g (planeOutput a b (T.W i))) • T.U i := by
      ext p q
      have hh:=congrArg g (native_group_projection hT G a b t l f hf (Matrix.single q p 1)
        (outerRightLin h s) (fun i hi=>by rw [hG i hi,mul_zero]))
      rw [rowLane_output,map_sum] at hh
      simp_rw [map_smul,smul_eq_mul,alpha_coordinate_matrix] at hh
      have hrow : rowApply h (Matrix.single q p (1:K))=h q • Pi.single p (1:K) := by
        funext j
        change (∑ q',h q'*Matrix.single q p (1:K) q' j)=_
        by_cases hj:j=p
        · subst j
          simp [Matrix.single_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
        · simp [Matrix.single_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite,ite_and,hj,Ne.symm hj]
      rw [hrow,map_smul,map_smul,map_smul,smul_eq_mul] at hh
      change h q * dualAxis L g p =
        ∑ i∈fibreLabels G t l,T.U i p q*T.beta (outerRightLin h s) i*
          g (planeOutput a b (T.W i)) at hh
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
      change dualAxis L g p*h q=
        ∑ i∈fibreLabels G t l,(T.beta (outerRightLin h s) i*g (planeOutput a b (T.W i)))*T.U i p q
      calc
        _ = h q*dualAxis L g p := mul_comm _ _
        _ = ∑ i∈fibreLabels G t l,T.U i p q*T.beta (outerRightLin h s) i*g (planeOutput a b (T.W i)) := hh
        _ = _ := by
          congr 1
          funext i
          ring
    rw [he]
    exact Submodule.sum_mem _ (fun i hi=>Submodule.smul_mem _ _ (activeU_mem T _ i hi))
  intro M hM
  have hsum : (∑ q:Q,outerRightLin (Pi.single q 1) (fun p=>M p q))=M := by
    ext p j
    simp only [Matrix.sum_apply]
    change (∑ q,M p q * (Pi.single q (1:K):Q→K) j)=M p j
    simp [Pi.single_apply,mul_ite]
  rw [←hsum]
  exact Submodule.sum_mem _ (fun q _=>houter _ (hM q) _)

theorem projected_lane_mass
    {T:MatrixTape K P Q S I} (hT:T.BrentExact)
    (G:Finset I) (a b:P→K) (t:Outside G→K) (l:K)
    (f:PlaneOutputSpace K S→ₗ[K] PlaneOutputSpace K S)
    (hf:isFibreProjector T G a b t l f)
    (s:S→K) (hG:∀ i∈G,∀ h:Q→K,T.beta (outerRightLin h s) i=0) :
    Fintype.card Q*Module.finrank K (f.comp (rowLaneMap s a b)).range ≤
      (fibreLabels G t l).card := by
  have hh := Submodule.finrank_mono (projected_lane_bank_le hT G a b t l f hf s hG)
  rw [columnBank_finrank,dualAxis_finrank] at hh
  exact le_trans hh (activeU_finrank_le T _)

#print axioms dualAxis_dot
#print axioms dualAxis_finrank
#print axioms rowLane_output
#print axioms rowLaneMap_finrank_two
#print axioms projected_lane_bank_le
#print axioms projected_lane_mass
end M3SharpPlane
