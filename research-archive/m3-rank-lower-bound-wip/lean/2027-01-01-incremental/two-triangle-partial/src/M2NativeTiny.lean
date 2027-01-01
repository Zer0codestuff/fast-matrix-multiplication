import DyadTwoDimensional
import NativeDualSelectors

/-! Native 2×2 support bounds used only in the two-triangle core
rank calculation. Two independent 2×2 test matrices cannot share
at most three labels. No M3 rank lower bound is invoked. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
local notation "M2Tape" => MatrixTape K (Fin 2) (Fin 2) (Fin 2) I

theorem m2_support_nonzero {T:M2Tape} (h:T.BrentExact) (C:Mat2 K) (hC:C≠0)
    (G:Finset I) (hG:∀i∉G,T.gamma C i=0):2≤G.card:=by
  classical
  have hn:∃p:Fin 2,C.row p≠0:=by
    by_contra! hz
    apply hC
    ext p q
    exact congrFun (hz p) q
  obtain ⟨p,hp⟩:=hn
  have hli:LinearIndependent K (fun _:Fin 1=>C.row p):=linearIndependent_unique_iff.mpr hp
  have hh:=h.native_row_mass G (fun _:Fin 1=>C) (fun _=>p) (fun _ i hi=>hG i hi) hli
  simpa using hh

theorem m2_support_det_zero {T:M2Tape} (h:T.BrentExact) (C:Mat2 K)
    (G:Finset I) (hG:∀i∉G,T.gamma C i=0) (hc:G.card≤3):C.det=0:=by
  classical
  by_contra hn
  have hli:LinearIndependent K (fun j:Fin 2=>C.row j):=by
    apply linearIndependent_fin2.mpr
    refine ⟨?_,?_⟩
    · intro hz
      apply hn
      have h0:=congrFun hz (0:Fin 2)
      have h1:=congrFun hz (1:Fin 2)
      simp [Matrix.det_fin_two,show C 1 0=0 from h0,show C 1 1=0 from h1]
    · intro a ha
      apply hn
      have h0:=congrFun ha (0:Fin 2)
      have h1:=congrFun ha (1:Fin 2)
      change a*C 1 0=C 0 0 at h0
      change a*C 1 1=C 0 1 at h1
      rw [Matrix.det_fin_two,←h0,←h1]
      ring
  have hm:=h.native_row_mass G (fun _:Fin 2=>C) id (fun _ i hi=>hG i hi) hli
  simp at hm
  omega

/-- A nonzero matrix space confined to two fixed physical lines is
at most one-dimensional. Injectivity uses the actual single pivot. -/
theorem m2_double_line_rank (H R:Submodule K (Vec2 K)) (hH:Module.finrank K H≤1) (hR:Module.finrank K R≤1):
    Module.finrank K (doubleBank H R)≤1:=by
  classical
  by_cases hz:doubleBank H R=⊥
  · rw [hz,finrank_bot]
    omega
  obtain ⟨M,hM,hM0⟩:=(Submodule.ne_bot_iff _).mp hz
  have hpq:∃p q:Fin 2,M p q≠0:=by
    by_contra! he
    apply hM0
    ext p q;exact he p q
  obtain ⟨p,q,hpq⟩:=hpq
  let a:=M.col q
  let b:=M.row p
  have ha:a∈H:=hM.1 q
  have hb:b∈R:=hM.2 p
  have ha0:a≠0:=by intro he;exact hpq (congrFun he p)
  have hb0:b≠0:=by intro he;exact hpq (congrFun he q)
  have hlineH:K∙a=H:=by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ha)
    rw [finrank_span_singleton ha0]
    exact hH
  have hlineR:K∙b=R:=by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hb)
    rw [finrank_span_singleton hb0]
    exact hR
  let f:doubleBank H R→ₗ[K]K:=
    { toFun:=fun N=>N.val p q
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }
  have hfi:Function.Injective f:=by
    apply (injective_iff_map_eq_zero _).mpr
    intro N hN
    change N.val p q=0 at hN
    have hbN:N.val.row p∈K∙b:=hlineR.symm ▸ N.property.2 p
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hbN
    have hc0:c=0:=by
      have he:=congrFun hc q
      change c*M p q=N.val p q at he
      rw [hN] at he
      exact (mul_eq_zero.mp he).resolve_right hpq
    have hrow:∀j,N.val p j=0:=by
      intro j
      have he:=congrFun hc j
      change c*M p j=N.val p j at he
      simpa [hc0] using he.symm
    apply Subtype.ext
    ext i j
    have haN:N.val.col j∈K∙a:=hlineH.symm ▸ N.property.1 j
    obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp haN
    have hd0:d=0:=by
      have he:=congrFun hd p
      change d*M p q=N.val p j at he
      rw [hrow j] at he
      exact (mul_eq_zero.mp he).resolve_right hpq
    have he:=congrFun hd i
    change d*M i q=N.val i j at he
    simpa [hd0] using he.symm
  have hd:=LinearMap.finrank_le_finrank_of_injective hfi
  rw [Module.finrank_self] at hd
  exact hd

theorem m2_support_pair_impossible {T:M2Tape} (h:T.BrentExact)
    (A B:Mat2 K) (hli:LinearIndependent K (![A,B]:Fin 2→Mat2 K))
    (G:Finset I) (hA:∀i∉G,T.gamma A i=0) (hB:∀i∉G,T.gamma B i=0) (hcard:G.card≤3):False:=by
  classical
  let E:=Submodule.span K (Set.range (![A,B]:Fin 2→Mat2 K))
  have hE:Module.finrank K E=2:=by rw [show E=Submodule.span K (Set.range (![A,B]:Fin 2→Mat2 K)) from rfl,finrank_span_eq_card hli,Fintype.card_fin]
  have hs:supported T G E:=by
    intro C hC i hi
    let f:(Mat2 K)→ₗ[K]K:= (LinearMap.proj i).comp T.gammaLin
    have hz:E≤f.ker:=by
      apply Submodule.span_le.mpr
      rintro M ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      fin_cases j
      · exact hA i hi
      · exact hB i hi
    exact LinearMap.mem_ker.mp (hz hC)
  have hm:=native_col_mass h G E hs
  rw [Fintype.card_fin] at hm
  have hr:=row_mass_to_V h G E hs
  rw [Fintype.card_fin] at hr
  have hv:Module.finrank K (activeV T G)≤G.card:=by
    have he:=finrank_range_le_card (R:=K) (fun i:{i // i∈G}=>T.V i)
    rwa [Fintype.card_coe] at he
  have hC:Module.finrank K (colAggregate E)≤1:=by omega
  have hR:Module.finrank K (rowAggregate E)≤1:=by omega
  have hle:=Submodule.finrank_mono (test_le_doubleBank E)
  have hd:=m2_double_line_rank (colAggregate E) (rowAggregate E) hC hR
  change Module.finrank K E≤Module.finrank K ↥(doubleBank (colAggregate E) (rowAggregate E)) at hle
  rw [hE] at hle
  exact (by omega : ¬ (2:ℕ)≤1) (hle.trans hd)

#print axioms m2_support_nonzero
#print axioms m2_support_det_zero
#print axioms m2_double_line_rank
#print axioms m2_support_pair_impossible
end M3TwoTriangle
