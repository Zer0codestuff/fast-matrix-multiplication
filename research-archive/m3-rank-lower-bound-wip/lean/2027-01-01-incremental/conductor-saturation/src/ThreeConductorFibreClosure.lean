import ResponseFibreGeometry
import SecondEvalGroupCap
import SmallDyadCapacity
import StrongPointcap
import SharpPlane
/-! Elementary all-slot t=3 response-rank-five fibre obstruction. It
works for both product ranks five and six, bypassing GRS, conics in
dyad loci, and sharp ordinary four-dimensional coefficient caps. -/
namespace M3Foundation
open Module M3Native M3Conductor M3SharpPlane M3Integration
variable {K I Z : Type*} [Field K] [IsAlgClosed K] [Fintype I]
variable [AddCommGroup Z] [Module K Z] [Module.Finite K Z]

noncomputable def restrictDual (X:Submodule K Z) : Module.Dual K Z→ₗ[K]Module.Dual K X where
  toFun f:=f.comp X.subtype
  map_add' f g:=rfl
  map_smul' c f:=rfl

theorem restrictDual_coann_ker (H:Submodule K (Module.Dual K Z)) :
    (restrictDual H.dualCoannihilator).ker=H := dualRestrict_ker H

theorem MatrixTape.BrentExact.W_colgroup_small_caps
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (L:Submodule K (Fin 3→K)) (G:Finset I) (hG:∀ i∈G,∀ p,(fun s=>T.W i s p) ∈ L) :
    (Module.finrank K L≤1→G.card≤3)∧(Module.finrank K L≤2→G.card≤8) := by
  classical
  constructor
  · intro hn
    by_cases hz:L=⊥
    · let a:Fin 3→K:=Pi.single 0 1
      have ha:a≠0:=by simp [a]
      apply M3Native.strong_point3 h.rotate.rotate (by omega) a ha G
      intro i hi p
      have hh:=hG i hi p
      rw [hz,Submodule.mem_bot] at hh
      refine ⟨0,fun s=>?_⟩
      change T.W i s p=0*a s
      rw [zero_mul]
      exact congrFun hh s
    · obtain ⟨a,ha,ha0⟩:=(Submodule.ne_bot_iff _).mp hz
      have hEq:K∙a=L:=Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ha) (by rwa [finrank_span_singleton ha0])
      apply M3Native.strong_point3 h.rotate.rotate (by omega) a ha0 G
      intro i hi p
      have hh:=hG i hi p
      rw [← hEq] at hh
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hh
      exact ⟨c,fun s=>by change T.W i s p=c*a s;exact (congrFun hc s).symm⟩
  · intro hn
    obtain ⟨H,hLH,hH⟩:=extend_to_two L hn (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin];decide)
    exact sharp_plane8 h.rotate.rotate (by simp) (by simp) (by simp) (by omega) H hH G (fun i hi p=>hLH (hG i hi p))

theorem responseWord_nonzero (b:Z→ₗ[K]K) (hb:b≠0) (a:Fin 3→K) (ha:a≠0) :
    responseWordEmbed b a≠0 := by
  intro hz
  have he:responseWordEmbed b a=responseWordEmbed b (0:Fin 3→K):=by rw [map_zero];exact hz
  exact ha (responseWordEmbed_injective b hb he)

theorem responseWord_same_line_left (b c:Z→ₗ[K]K) (hb:b≠0) (a v:Fin 3→K)
    (hv:v≠0) (h:responseWordEmbed b a∈K∙responseWordEmbed c v) : a∈K∙v := by
  obtain ⟨m,hm⟩:=Submodule.mem_span_singleton.mp h
  have hnon:∃ z:Z,b z≠0 := by by_contra! hz;exact hb (LinearMap.ext hz)
  obtain ⟨z,hz⟩:=hnon
  have hh:=congrArg (fun f:Z→ₗ[K](Fin 3→K)=>f z) hm
  change m•(c z•v)=b z•a at hh
  refine Submodule.mem_span_singleton.mpr ⟨(b z)⁻¹*(m*c z),?_⟩
  rw [←smul_smul,←smul_smul,hh,smul_smul,inv_mul_cancel₀ hz,one_smul]

theorem MatrixTape.BrentExact.response_fibre_no_high_three
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (hW:∀ i,T.W i≠0) (R:Submodule K (Z→ₗ[K](Fin 3→K))) (hR:Module.finrank K R=5)
    (b:I→Module.Dual K Z)
    (hcols:∀ i p,(fun s=>T.W i s p)∈responseFibre R (b i))
    (hcap:∀ (H:Submodule K (Module.Dual K Z)),Module.finrank K H≤2→∀ G:Finset I,
      (∀ i∈G,b i∈H)→G.card≤6+Module.finrank K H) :
    ∀ i,b i≠0→(T.W i).rank≤1 := by
  classical
  have hcapW := h.W_colgroup_small_caps hI
  have hWcol (i:I):∃ p:Fin 3,(fun s=>T.W i s p)≠0 := by
    by_contra! hn
    apply hW i
    ext s p
    exact congrFun (hn p) s
  intro i0 hb0
  by_contra! hbad
  have hhi:2≤Module.finrank K (responseFibre R (b i0)):=le_trans hbad (responseFibre_matrix_rank_le R (b i0) (T.W i0) (hcols i0))
  let L:=K∙b i0
  have hL:Module.finrank K L=1:=finrank_span_singleton hb0
  have hOutside (H:Submodule K (Module.Dual K Z)) (hH:Module.finrank K H≤2) :
      15-Module.finrank K H≤(Finset.univ.filter (fun i:I=>b i∉H)).card := by
    let G:=Finset.univ.filter (fun i:I=>b i∈H)
    have hc:=hcap H hH G (fun i hi=>(Finset.mem_filter.mp hi).2)
    have he:Finset.univ.filter (fun i:I=>b i∉H)=Gᶜ := by ext i;simp [G]
    rw [he,Finset.card_compl,hI]
    omega
  by_cases hsecond:∃ j:I,b j∉L ∧ 2≤Module.finrank K (responseFibre R (b j))
  · obtain ⟨j,hj,hjh⟩:=hsecond
    let H:=L⊔K∙b j
    have hb1:b j≠0:=by intro hz;apply hj;rw [hz];exact L.zero_mem
    have hH:Module.finrank K H=2 := by
      change Module.finrank K (L⊔K∙b j : Submodule K (Module.Dual K Z))=2
      rw [Submodule.finrank_sup_span_singleton hj,hL]
    let X:=H.dualCoannihilator
    let R':=R.map (restrictResponse (S:=Fin 3) X)
    have hX0 (z:X):b i0 z.val=0 := (Submodule.mem_dualCoannihilator z.val).mp z.property _ ((show L≤H from le_sup_left) (Submodule.mem_span_singleton_self _))
    have hX1 (z:X):b j z.val=0 := (Submodule.mem_dualCoannihilator z.val).mp z.property _ ((show K∙b j≤H from le_sup_right) (Submodule.mem_span_singleton_self _))
    have hr':Module.finrank K R'≤1:=by
      have hh:=restriction_rank_budget_two R X (b i0) (b j) hb0 hb1 hj hX0 hX1
      change Module.finrank K R'+_+_≤_ at hh
      omega
    let G:=Finset.univ.filter (fun i:I=>b i∉H)
    have hG:13≤G.card:=by have hh:=hOutside H hH.le;rw [hH] at hh;exact hh
    obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0<G.card)
    obtain ⟨p,hp⟩:=hWcol i
    let a:Fin 3→K:=fun s=>T.W i s p
    have hnon (k:I) (hk:k∈G):restrictDual X (b k)≠0 := by
      intro hz
      apply (Finset.mem_filter.mp hk).2
      rw [← restrictDual_coann_ker H]
      exact hz
    have hmem (k:I) (p':Fin 3):responseWordEmbed (restrictDual X (b k)) (fun s=>T.W k s p')∈R' := by
      refine ⟨responseWordEmbed (b k) (fun s=>T.W k s p'),hcols k p',rfl⟩
    let d:=responseWordEmbed (restrictDual X (b i)) a
    have hd0:d≠0:=responseWord_nonzero _ (hnon i hi) a hp
    have hEq:K∙d=R':=Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (hmem i p)) (by rwa [finrank_span_singleton hd0])
    have hall (k:I) (hk:k∈G) (p':Fin 3):(fun s=>T.W k s p')∈K∙a := by
      have hm:=hmem k p'
      rw [← hEq] at hm
      exact responseWord_same_line_left _ _ (hnon k hk) _ _ hp hm
    have hsmall: G.card≤3 := (hcapW (K∙a) G hall).1 (by rw [finrank_span_singleton hp])
    omega
  · push_neg at hsecond
    let X:=L.dualCoannihilator
    let R':=R.map (restrictResponse (S:=Fin 3) X)
    have hX (z:X):b i0 z.val=0 := (Submodule.mem_dualCoannihilator z.val).mp z.property _ (Submodule.mem_span_singleton_self _)
    have hr':Module.finrank K R'≤3:=by
      have hh:=restriction_rank_budget_one R X (b i0) hb0 hX
      change Module.finrank K R'+_≤_ at hh
      omega
    let G:=Finset.univ.filter (fun i:I=>b i∉L)
    have hG:14≤G.card:=by have hh:=hOutside L (by omega);rw [hL] at hh;exact hh
    let J:={i // i∈G}
    have hcol (i:J):∃ a:Fin 3→K,a≠0 ∧ (∀ p,(fun s=>T.W i.val s p)∈K∙a) ∧ responseWordEmbed (b i.val) a∈R := by
      obtain ⟨p,hp⟩:=hWcol i.val
      let a:Fin 3→K:=fun s=>T.W i.val s p
      have hlow:Module.finrank K (responseFibre R (b i.val))≤1 := by
        exact Nat.lt_succ_iff.mp (hsecond i.val ((Finset.mem_filter.mp i.property).2))
      have ha:=hcols i.val p
      have hEq:K∙a=responseFibre R (b i.val) := Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ha) (by rwa [finrank_span_singleton hp])
      exact ⟨a,hp,fun p'=>hEq.symm ▸ hcols i.val p',ha⟩
    choose a ha hcol' hmem using hcol
    let e:=Module.finBasis K X
    let b' : J→Fin (Module.finrank K X)→K:=fun i=>dualBasisEval e (restrictDual X (b i.val))
    have hb' (i:J):b' i≠0 := by
      intro hz
      apply (Finset.mem_filter.mp i.property).2
      rw [← restrictDual_coann_ker L]
      apply dualBasisEval_injective e
      simpa [b'] using hz
    have hspan:Module.finrank K (Submodule.span K (Set.range fun i=>Matrix.vecMulVec (a i) (b' i)))≤3 := by
      have hle:Submodule.span K (Set.range fun i=>Matrix.vecMulVec (a i) (b' i))≤R'.map (responseBasisMatrix e) := by
        apply Submodule.span_le.mpr
        rintro M ⟨i,rfl⟩
        refine ⟨restrictResponse X (responseWordEmbed (b i.val) (a i)),⟨_,hmem i,rfl⟩,?_⟩
        rw [restrictResponse_word,responseBasisMatrix_word]
        rfl
      exact (Submodule.finrank_mono hle).trans ((Submodule.finrank_map_le _ _).trans hr')
    let incl:J↪I:=⟨Subtype.val,Subtype.val_injective⟩
    have hleft (H:Submodule K (Fin 3→K)) (A:Finset J) (hA:∀ i∈A,a i∈H):
        (Module.finrank K H≤1→A.card≤3)∧(Module.finrank K H≤2→A.card≤8) := by
      have hh (i:I) (hi:i∈A.map incl) (p:Fin 3):(fun s=>T.W i s p)∈H := by
        obtain ⟨k,hk,hki⟩:=Finset.mem_map.mp hi
        subst i
        exact ((Submodule.span_singleton_le_iff_mem _ _).mpr (hA k hk)) (hcol' k p)
      have hb:=hcapW H (A.map incl) hh
      simpa only [Finset.card_map] using hb
    have hright (H:Submodule K (Fin (Module.finrank K X)→K)) (hH:Module.finrank K H≤1)
        (A:Finset J) (hA:∀ i∈A,b' i∈H):A.card≤8 := by
      let f:Module.Dual K Z→ₗ[K](Fin (Module.finrank K X)→K):=(dualBasisEval e).comp (restrictDual X)
      have hk:f.ker=L := by
        apply Eq.trans ?_ (restrictDual_coann_ker L)
        ext v
        change dualBasisEval e (restrictDual X v)=0↔restrictDual X v=0
        constructor
        · intro hz;apply dualBasisEval_injective e;simpa using hz
        · intro hz;rw [hz,map_zero]
      have hd:=finrank_preimage_bound f H
      rw [hk,hL] at hd
      have hh (i:I) (hi:i∈A.map incl):b i∈H.comap f := by
        obtain ⟨k,hk,hki⟩:=Finset.mem_map.mp hi
        subst i
        exact hA k hk
      have hc:=hcap (H.comap f) (by omega) (A.map incl) hh
      rw [Finset.card_map] at hc
      omega
    have hsmall:=small_dyad_bank_capacity a b' ha hb' hspan
      (fun H hH A hA=>(hleft H A hA).1 hH)
      (fun H hH A hA=>(hleft H A hA).2 hH) hright
    rw [Fintype.card_coe] at hsmall
    omega

#print axioms MatrixTape.BrentExact.response_fibre_no_high_three
end M3Foundation
