import NormalizeDyadBank
import CompletionDetGauge
import HankelSpan

/-! Explicit all-characteristic classification of the zero-free
five-dimensional dyad bank: at most six projective nodes, or common
binary-quadratic parameterization in both physical bases.  This avoids
an algebraic-geometric degree/separability premise. -/
open scoped Matrix BigOperators
namespace M3Integration
variable {K J:Type*} [Field K] [IsAlgClosed K] [Fintype J] [DecidableEq J]

theorem mds_seven_dyad_Hankel
    (a b:J→Fin 3→K)
    (ha:∀ j,a j≠0) (hb:∀ j,b j≠0)
    (hDistinct:∀ j k,j≠k→Matrix.vecMulVec (a k) (b k)∉K∙Matrix.vecMulVec (a j) (b j))
    (haRank:∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)))
    (hbRank:∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>b j.val)))
    (hspan:Module.finrank K (Submodule.span K
      (Set.range fun j=>Matrix.vecMulVec (a j) (b j)))=5) (hcount:7≤Fintype.card J) :
    ∃ A B:(Fin 3→K)≃ₗ[K](Fin 3→K),
      ∀ u v:Fin 3→K,u≠0→v≠0→Matrix.vecMulVec u v∈
        Submodule.span K (Set.range fun j=>Matrix.vecMulVec (a j) (b j)) →
      ∃ l m c d:K,(l≠0 ∨ m≠0) ∧ c≠0 ∧ d≠0 ∧
        u=c • A (binaryQuadratic l m) ∧ v=d • B (binaryQuadratic l m) := by
  classical
  obtain ⟨L,R,f,hW',hD,hP,hC,hI,hx,hy,hxi,hyi⟩ :=
    normalized_chart_of_MDS_seven a b ha hb hDistinct haRank hbRank hspan hcount
  let W:=Submodule.span K (Set.range fun j=>Matrix.vecMulVec (a j) (b j))
  let W':=W.map (dyadGauge L R).toLinearMap
  let x:=L (a (f 4))
  let y:=R (b (f 4))
  obtain ⟨L',R',hL',hR'⟩:=completionCoefficientGauges x y hx hy hxi hyi
  have H:=normalizedBank_eq_gaugedHankel W' hW' hD x y hP hC L' R' hL' hR'
  refine ⟨L'.trans L.symm,R'.trans R.symm,?_⟩
  intro u v hu hv huv
  let a':=L'.symm (L u)
  let b':=R'.symm (R v)
  have hmem:Matrix.vecMulVec (L u) (R v)∈W' :=
    ⟨Matrix.vecMulVec u v,huv,dyadGauge_outer L R _ _⟩
  rw [H] at hmem
  obtain ⟨M,hM,he⟩:=hmem
  have hh := congrArg (dyadGauge L' R').symm he
  simp only [LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,dyadGauge_symm_outer] at hh
  have hh':Matrix.vecMulVec a' b'∈hankelBank K := hh ▸ hM
  have ha':a'≠0 := by
    intro he
    apply hu
    apply L.injective
    apply L'.symm.injective
    simpa [a'] using he
  have hb':b'≠0 := by
    intro he
    apply hv
    apply R.injective
    apply R'.symm.injective
    simpa [b'] using he
  obtain ⟨l,m,c,d,hlm,hc,hd,hea,heb⟩:=hankel_rankone_quadratic a' b' ha' hb' hh'
  refine ⟨l,m,c,d,hlm,hc,hd,?_ ,?_⟩
  · have h:=congrArg (L'.trans L.symm) hea
    change L.symm (L' (L'.symm (L u)))=L.symm (L' (c • binaryQuadratic l m)) at h
    change u=c • L.symm (L' (binaryQuadratic l m))
    simpa only [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply,map_smul] using h
  · have h:=congrArg (R'.trans R.symm) heb
    change R.symm (R' (R'.symm (R v)))=R.symm (R' (d • binaryQuadratic l m)) at h
    change v=d • R.symm (R' (binaryQuadratic l m))
    simpa only [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply,map_smul] using h


theorem zeroFree_five_dyad_dichotomy
    (a b:J→Fin 3→K)
    (ha:∀ j,a j≠0) (hb:∀ j,b j≠0)
    (hDistinct:∀ j k,j≠k→Matrix.vecMulVec (a k) (b k)∉K∙Matrix.vecMulVec (a j) (b j))
    (hz:∀ x y:Fin 3→K,x≠0→y≠0→evalBank a x*evalBank b y≠0)
    (hspan:Module.finrank K (Submodule.span K
      (Set.range fun j=>Matrix.vecMulVec (a j) (b j)))=5) :
    Fintype.card J≤6 ∨ ∃ A B:(Fin 3→K)≃ₗ[K](Fin 3→K),
      ∀ j:J,∃ l m c d:K,(l≠0 ∨ m≠0) ∧ c≠0 ∧ d≠0 ∧
        a j=c • A (binaryQuadratic l m) ∧ b j=d • B (binaryQuadratic l m) := by
  by_cases hn:Fintype.card J≤6
  · exact Or.inl hn
  · right
    have hc:Module.finrank K (dyadCode a b)=5 := by rw [dyadCode_rank_eq_span,hspan]
    obtain ⟨_,_,haRank,hbRank⟩:=zeroFree_dyad_MDS a b (by decide) (by decide) hc ha hb hDistinct hz
    obtain ⟨A,B,hAB⟩:=mds_seven_dyad_Hankel a b ha hb hDistinct haRank hbRank hspan (by omega)
    exact ⟨A,B,fun j=>hAB (a j) (b j) (ha j) (hb j) (Submodule.subset_span ⟨j,rfl⟩)⟩

#print axioms mds_seven_dyad_Hankel
#print axioms zeroFree_five_dyad_dichotomy
end M3Integration
