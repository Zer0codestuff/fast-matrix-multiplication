import NativePartialPair
import RankTwoImageFamily
import TwoDimBank
import SecondPairRelation
/-! Native t=3 makes each nonzero input row-map rank at least two:
otherwise fixed-u second responses are contained in a 2×1 bank, which
contradicts injectivity of the three-dimensional conductor. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native M3Conductor
variable {K I:Type*} [Field K] [Fintype I]

noncomputable def MatrixTape.BrentExact.secondRowFamily
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K) :
    (Fin 3→K)→ₗ[K]((Fin 3→K)→ₗ[K](T.secondZ eta→ₗ[K](Fin 3→K))) where
  toFun u:=h.secondRowMap eta u
  map_add' u v:=by
    apply LinearMap.ext
    intro r
    apply LinearMap.ext
    intro z
    funext q
    have he: (h.secondRep eta (u+v) z).val=(h.secondRep eta u z).val+(h.secondRep eta v z).val:=
      congrArg Subtype.val ((h.secondRepInput eta z).map_add u v)
    change Matrix.vecMul r (h.secondRep eta (u+v) z).val q=Matrix.vecMul r (h.secondRep eta u z).val q+Matrix.vecMul r (h.secondRep eta v z).val q
    rw [he,Matrix.vecMul_add]
    rfl
  map_smul' c u:=by
    apply LinearMap.ext
    intro r
    apply LinearMap.ext
    intro z
    funext q
    have he:(h.secondRep eta (c•u) z).val=c•(h.secondRep eta u z).val:=congrArg Subtype.val ((h.secondRepInput eta z).map_smul c u)
    change Matrix.vecMul r (h.secondRep eta (c•u) z).val q=c*Matrix.vecMul r (h.secondRep eta u z).val q
    rw [he,Matrix.vecMul_smul]
    rfl

theorem MatrixTape.BrentExact.secondRowMap_rank_ge_two
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta u:Fin 3→K)
    (heta:eta≠0) (hu:u≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (ht:Module.finrank K (T.secondZ eta)=3) :
    2≤Module.finrank K (h.secondRowMap eta u).range := by
  let A:=h.secondRowMap eta u
  let L:=laneAnnihilator A.ker
  let H:=laneAnnihilator (K∙eta)
  have hH:Module.finrank K H=2:=by
    have hh:=laneAnnihilator_finrank (K∙eta)
    rw [finrank_span_singleton heta,Fintype.card_fin] at hh
    change Module.finrank K H+1=3 at hh
    omega
  by_contra! hbad
  change Module.finrank K A.range<2 at hbad
  have hA:=LinearMap.finrank_range_add_finrank_ker A
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hA
  have hL:=laneAnnihilator_finrank A.ker
  rw [Fintype.card_fin] at hL
  change Module.finrank K L+Module.finrank K A.ker=3 at hL
  have hsmall:Module.finrank K L≤1:=by omega
  have hB (z:T.secondZ eta) : (h.secondRep eta u z).val.transpose∈doubleBank H L := by
    constructor
    · intro s
      change dotLin (fun p=>(h.secondRep eta u z).val s p)∈(K∙eta).dualAnnihilator
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro r hr
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hr
      rw [←hc,map_smul]
      have hz := congrFun (h.secondRep_zero eta u z) s
      change dotProduct (fun p=>(h.secondRep eta u z).val s p) eta=0 at hz
      change c*dotProduct (fun p=>(h.secondRep eta u z).val s p) eta=0
      rw [hz,mul_zero]
    · intro p
      change dotLin (fun s=>(h.secondRep eta u z).val s p)∈A.ker.dualAnnihilator
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro r hr
      have hz:=LinearMap.congr_fun (show A r=0 from hr) z
      have hh:=congrFun hz p
      change Matrix.vecMul r (h.secondRep eta u z).val p=0 at hh
      change dotProduct (fun s=>(h.secondRep eta u z).val s p) r=0
      rwa [dotProduct_comm]
  let f:T.secondZ eta→ₗ[K]doubleBank H L:=(
    (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap.comp
      ((rightApply (S:=Fin 3) eta).ker.subtype.comp (h.secondRep eta u))).codRestrict _ hB
  have hf:Function.Injective f:=LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff f.ker).mpr (fun z hz=>by
    by_contra hn
    have he:(h.secondRep eta u z).val.transpose=0:=congrArg Subtype.val (show f z=0 from hz)
    have he':(h.secondRep eta u z).val=0:=by ext s p;exact congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M p s) he
    exact h.secondRep_nonzero eta h1 hnz u hu z (fun h0=>hn (Subtype.ext h0)) he'))
  have hd:=LinearMap.finrank_le_finrank_of_injective hf
  rw [ht,doubleBank_finrank_two_left H L hH] at hd
  omega

theorem MatrixTape.BrentExact.secondRowFamily_small_total
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (ht:Module.finrank K (T.secondZ eta)=3)
    (hpair:∀ u v,Module.finrank K ((h.secondRowMap eta u).range⊔(h.secondRowMap eta v).range:
      Submodule K (T.secondZ eta→ₗ[K](Fin 3→K)))≤3) :
    ∃ H:Submodule K (T.secondZ eta→ₗ[K](Fin 3→K)),Module.finrank K H≤3 ∧ ∀ u,(h.secondRowMap eta u).range≤H := by
  exact rank_two_image_family_le_three (h.secondRowFamily eta) (by simp [Module.finrank_fintype_fun_eq_card])
    (by simp [Module.finrank_fintype_fun_eq_card]) (fun u hu=>h.secondRowMap_rank_ge_two eta u heta hu h1 hnz ht) hpair

#print axioms MatrixTape.BrentExact.secondRowMap_rank_ge_two
#print axioms MatrixTape.BrentExact.secondRowFamily_small_total
end M3Foundation
