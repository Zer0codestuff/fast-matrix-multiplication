import ConductorSupportGeneric
import EvalPlaneEight
import NativeThree
/-! A first conductor of physical product dimension e>=3 has a
word whose native representative is concise, by full support and the
sharp generic eval-plane cap eight against native f3>=9. -/
namespace M3Foundation
open M3Conductor M3Native
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

noncomputable def conductorSupportSet (d:I→K) : Finset I := by
  classical
  exact Finset.univ.filter (fun i=>d i≠0)

theorem firstRepEvalSpan_eq_evalOn (T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta:Fin 3→K) (d:I→K) :
    firstRepEvalSpan T eta d=(evalOn (activeU T (conductorSupportSet d)) eta).range := by
  classical
  let G:=conductorSupportSet d
  let f:=rightApply eta (S:=Fin 3)
  have hr : (evalOn (activeU T G) eta).range=(activeU T G).map f := by
    ext x; constructor
    · rintro ⟨y,rfl⟩; exact ⟨y.val,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩; exact ⟨⟨y,hy⟩,rfl⟩
  rw [hr,activeU,Submodule.map_span]
  unfold firstRepEvalSpan
  congr 1
  ext x; constructor
  · rintro ⟨i,rfl⟩
    exact ⟨T.U i.val,⟨⟨i.val,by simp [G,conductorSupportSet,i.property]⟩,rfl⟩,rfl⟩
  · rintro ⟨U,⟨i,rfl⟩,rfl⟩
    have he : d i.val≠0 := by simpa [G,conductorSupportSet] using i.property
    exact ⟨⟨i.val,he⟩,rfl⟩

theorem MatrixTape.BrentExact.exists_full_first_eval_of_e_ge_three
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h : T.BrentExact)
    (hI:Fintype.card I=21) (eta:Fin 3→K)
    (hgood : ∀ G : Finset I, Module.finrank K (evalOn (activeU T G) eta).range ≤ 2 →
      ∀ x : Fin 3→K, Module.finrank K (evalOn (activeU T G) x).range ≤ 2)
    (he : 3≤Module.finrank K (T.conductorE eta)) :
    ∃ d:T.conductorD eta,firstRepEvalSpan T eta d.val=⊤ := by
  classical
  obtain ⟨d,hd⟩:= exists_full_support_word (T.conductorD eta)
  let G:=conductorSupportSet d.val
  let E:=T.physicalE eta
  have hE : supported T G E := by
    intro C hC i hi
    have hzero : d.val i=0 := by simpa [G,conductorSupportSet] using hi
    have hle : T.conductorE eta ≤ (LinearMap.proj i).ker := by
      apply Submodule.span_le.mpr
      rintro w ⟨m,hm,b,hb,rfl⟩
      change m i*b i=0
      have hb0:b i=0 := by
        by_contra hb0
        exact (hd ⟨b,hb⟩ i hb0) hzero
      rw [hb0,mul_zero]
    exact hle hC
  have hdE : 3≤Module.finrank K E := by rw [h.finrank_physicalE eta]; exact he
  let e := Module.finBasis K E
  let f : Fin 3↪Fin (Module.finrank K E) := ⟨fun i=>⟨i.val,by omega⟩,fun i j he=>Fin.ext (congrArg (fun z:Fin (Module.finrank K E)=>z.val) he)⟩
  let v : Fin 3→Matrix (Fin 3) (Fin 3) K := fun j=>(e (f j)).val
  have hli : LinearIndependent K v := (e.linearIndependent.comp f f.injective).map' E.subtype (by simp)
  let L:=Submodule.span K (Set.range v)
  have hL : L≤E := Submodule.span_le.mpr fun x ⟨j,hj⟩=>hj ▸ (e (f j)).property
  have h3 : Module.finrank K L=3 := by rw [finrank_span_eq_card hli,Fintype.card_fin]
  have h9 := native_three h (by simp) (by simp) G L (fun C hC=>hE C (hL hC)) h3
  change 3*Fintype.card (Fin 3)≤G.card at h9
  simp only [Fintype.card_fin] at h9
  refine ⟨d,?_⟩
  by_contra hn
  have hdim : Module.finrank K (firstRepEvalSpan T eta d.val)≤2 := by
    by_contra! hbad
    apply hn
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
    have hmax := Submodule.finrank_le (firstRepEvalSpan T eta d.val)
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hmax
    omega
  rw [firstRepEvalSpan_eq_evalOn] at hdim
  have h8 := h.evalPlane_all_x_eight hI G (hgood G hdim)
  omega

/-- Actual t=2 nonminimal branch contradiction for e>=3. The generic
maximal-evaluation condition is supplied by the existing polynomial open. -/
theorem MatrixTape.BrentExact.secondProduct_le_four_of_e_ge_three
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h : T.BrentExact)
    (hI:Fintype.card I=21) (eta:Fin 3→K) (heta:eta≠0)
    (hgood : ∀ G : Finset I, Module.finrank K (evalOn (activeU T G) eta).range ≤ 2 →
      ∀ x : Fin 3→K, Module.finrank K (evalOn (activeU T G) x).range ≤ 2)
    (he : 3≤Module.finrank K (T.conductorE eta))
    (ht : Module.finrank K (T.secondZ eta)=2)
    (h1 : 1∈T.maskSpace eta)
    (hnz : ∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0) :
    Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))≤4 := by
  obtain ⟨d,hd⟩:=h.exists_full_first_eval_of_e_ge_three hI eta hgood he
  have hl:=h.secondResponse_rank_le_five hI eta heta hgood
  exact h.secondProduct_le_four_of_full_first_eval eta heta (by simp) (by simp) (by simp) ht h1 hnz hl d hd

#print axioms MatrixTape.BrentExact.exists_full_first_eval_of_e_ge_three
#print axioms MatrixTape.BrentExact.secondProduct_le_four_of_e_ge_three
end M3Foundation
