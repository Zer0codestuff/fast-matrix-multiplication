import RegularLawRankOpen
/-! Projective axes and invertible label reweightings preserve the
intrinsic fixed-line relation predicate; no transformed polynomial or
moving-axis genericity is assumed. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [Fintype I]

theorem nonzero_smul_map_mem_line_iff (D:(I→K)→ₗ[K](I→K)) (hD:Function.Injective D)
    (u t:I→K) (a b:K) (ha:a≠0) (hb:b≠0) : a•D u∈K∙(b•D t)↔u∈K∙t:=by
  constructor
  · intro hm
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
    have he:D ((c*b)•t)=D (a•u):=by
      rw [map_smul,map_smul,←smul_smul]
      exact hc
    have hh:=hD he
    refine Submodule.mem_span_singleton.mpr ⟨a⁻¹*(c*b),?_⟩
    rw [mul_smul,hh,smul_smul,inv_mul_cancel₀ ha,one_smul]
  · intro hm
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
    refine Submodule.mem_span_singleton.mpr ⟨(a*c)/b,?_⟩
    rw [smul_smul,div_mul_cancel₀ _ hb,←smul_smul,←map_smul,hc]

theorem pairLineRelation_transport_iff (D:(I→K)→ₗ[K](I→K)) (hD:Function.Injective D)
    (x y t:I→K) (a b c:K) (ha:a≠0) (hb:b≠0) (hc:c≠0):
    PairLineRelation (a•D x) (b•D y) (c•D t)↔PairLineRelation x y t:=by
  classical
  constructor
  · rintro ⟨d,hd,hm⟩
    let e:Fin 2→K:=![d 0*a,d 1*b]
    have he:e≠0:=by
      intro hz;apply hd;funext i;fin_cases i
      · have h:=congrFun hz 0
        exact (mul_eq_zero.mp (show d 0*a=0 from h)).resolve_right ha
      · have h:=congrFun hz 1
        exact (mul_eq_zero.mp (show d 1*b=0 from h)).resolve_right hb
    refine ⟨e,he,?_⟩
    apply (nonzero_smul_map_mem_line_iff D hD _ _ 1 c one_ne_zero hc).mp
    rw [one_smul,map_add,map_smul,map_smul]
    change (d 0*a)•D x+(d 1*b)•D y∈K∙(c•D t)
    simpa [smul_smul] using hm
  · rintro ⟨d,hd,hm⟩
    let e:Fin 2→K:=![d 0/a,d 1/b]
    have he:e≠0:=by
      intro hz;apply hd;funext i;fin_cases i
      · exact (div_eq_zero_iff.mp (show d 0/a=0 from congrFun hz 0)).resolve_right ha
      · exact (div_eq_zero_iff.mp (show d 1/b=0 from congrFun hz 1)).resolve_right hb
    refine ⟨e,he,?_⟩
    have hh:(1:K)•D (d 0•x+d 1•y)∈K∙(c•D t):=(nonzero_smul_map_mem_line_iff D hD _ _ 1 c one_ne_zero hc).mpr hm
    rw [one_smul,map_add,map_smul,map_smul] at hh
    change (d 0/a)•(a•D x)+(d 1/b)•(b•D y)∈K∙(c•D t)
    rw [smul_smul,smul_smul,div_mul_cancel₀ _ ha,div_mul_cancel₀ _ hb]
    exact hh

theorem pairQuotientGeneric_transport (eta:Fin 3→K)
    (P Q P' Q':(Fin 3→K)→ₗ[K](I→K)) (t t':I→K)
    (D:(I→K)→ₗ[K](I→K)) (hD:Function.Injective D)
    (a b c:K) (ha:a≠0) (hb:b≠0) (hc:c≠0)
    (hP:∀ x,P' x=a•D (P x)) (hQ:∀ x,Q' x=b•D (Q x)) (ht:t'=c•D t)
    (h:PairQuotientGeneric eta P Q t):PairQuotientGeneric eta P' Q' t':=by
  refine ⟨?_,?_,?_⟩
  · intro hz x
    rw [hP,ht] at hz ⊢
    exact (nonzero_smul_map_mem_line_iff D hD _ _ a c ha hc).mpr (h.1 ((nonzero_smul_map_mem_line_iff D hD _ _ a c ha hc).mp hz) x)
  · intro hz x
    rw [hQ,ht] at hz ⊢
    exact (nonzero_smul_map_mem_line_iff D hD _ _ b c hb hc).mpr (h.2.1 ((nonzero_smul_map_mem_line_iff D hD _ _ b c hb hc).mp hz) x)
  · intro hz x
    rw [hP,hQ,ht] at hz ⊢
    exact (pairLineRelation_transport_iff D hD _ _ _ a b c ha hb hc).mpr (h.2.2 ((pairLineRelation_transport_iff D hD _ _ _ a b c ha hb hc).mp hz) x)

#print axioms pairQuotientGeneric_transport
end M3Atoms
