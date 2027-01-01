import StationaryPairUnique
import TwoDimBank
/-! Aggregate dimension two is impossible for a four-dimensional
partial row-image sum with a stationary first-conductor line. The
adjusted second matrix can be selected to equal the stationary test,
but its coefficient word vanishes on the stationary support. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Conductor M3Native
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]
namespace StationaryWordData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}

theorem partial_aggregate_not_two (S:StationaryWordData T eta) (h:T.BrentExact) (u v:RowVector K)
    (hm:∀ i,T.maskLin eta u i≠0) (hg:MaskRatioGeneric (T.maskSpace eta) (T.maskLin eta u) (T.maskLin eta v))
    (heta:eta≠0)
    (h0:∃ a:RowVector K,dotProduct v a=1∧dotProduct u a=0)
    (h1:∃ a:RowVector K,dotProduct v a=0∧dotProduct u a=1)
    (hL:Module.finrank K (rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v))=2)
    (hE:3≤Module.finrank K (h.nativePairRep eta u v).range) :
    Module.finrank K (rowPairAggregate (rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v)))≠2 := by
  let L:=rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v)
  let E:=(h.nativePairRep eta u v).range
  change Module.finrank K L=2 at hL
  change 3≤Module.finrank K E at hE
  intro hs
  change Module.finrank K (rowPairAggregate L)=2 at hs
  let c:=dotProduct v S.a/dotProduct u S.a
  have hw:(S.s,c•S.s)∈L:=S.station_row_pair_mem h u v hm
  have huniq:=S.partial_unique_rankone h u v hm hg heta h0 h1 hL hE hs.ge
  obtain ⟨t,ht,htL,hnorm⟩:=unique_rankone_pencil_triangular L hL hs S.s S.hs c hw huniq
  have hLI:LinearIndependent K (![S.s,t]:Fin 2→RowVector K):=
    (LinearIndependent.pair_iff' S.hs).mpr (fun r hr=>ht (Submodule.mem_span_singleton.mpr ⟨r,hr⟩))
  obtain ⟨φ0,φ,hφ00,hφ01,hφ0,hφ1⟩:=M3Native.dual_pair S.s t hLI
  let F:=dotFunctional φ
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord S.hs
  let k:L→ₗ[K]K:={
    toFun w:=(w.val.2 j-c*w.val.1 j)/S.s j
    map_add' x y:=by
      change ((x.val.2 j+y.val.2 j)-c*(x.val.1 j+y.val.1 j))/S.s j=_
      change _=(x.val.2 j-c*x.val.1 j)/S.s j+(y.val.2 j-c*y.val.1 j)/S.s j
      ring
    map_smul' a w:=by
      change (a*w.val.2 j-c*(a*w.val.1 j))/S.s j=a*((w.val.2 j-c*w.val.1 j)/S.s j)
      ring }
  have hnormk (w:L):∃ b:K,w.val=b•(S.s,c•S.s)+(k w)•(t,c•t+S.s) := by
    obtain ⟨b,d,he⟩:=hnorm w.val w.property
    have he1:=congrArg (fun w:RowVector K×RowVector K=>w.1 j) he
    have he2:=congrArg (fun w:RowVector K×RowVector K=>w.2 j) he
    change w.val.1 j=b*S.s j+d*t j at he1
    change w.val.2 j=b*(c*S.s j)+d*(c*t j+S.s j) at he2
    have hk:k w=d := by change (w.val.2 j-c*w.val.1 j)/S.s j=d;rw [he1,he2];field_simp [hj];ring
    exact ⟨b,by rw [hk];exact he⟩
  have hAdjusted (w:L):w.val.2-c•w.val.1=(k w)•S.s := by
    obtain ⟨b,he⟩:=hnormk w
    rw [he]
    funext p
    change (b*(c*S.s p)+k w*(c*t p+S.s p))-c*(b*S.s p+k w*t p)=k w*S.s p
    ring
  have hF0 (w:L):F w.val.1=k w:=by
    obtain ⟨b,he⟩:=hnormk w
    rw [he]
    change F (b•S.s+k w•t)=k w
    rw [map_add,map_smul,map_smul]
    change b*dotProduct φ S.s+k w*dotProduct φ t=k w
    rw [hφ0,hφ1,mul_zero,mul_one,zero_add]
  have hF1 (w:L):F w.val.2=c*k w:=by
    have he:=congrArg F (hAdjusted w)
    rw [map_sub,map_smul,map_smul,hF0] at he
    change F w.val.2-c*k w=k w*dotProduct φ S.s at he
    rw [hφ0,mul_zero] at he
    exact sub_eq_zero.mp he
  let y:E→ₗ[K]RowVector K:={
    toFun x p:=k (x.val p)
    map_add' x x':=by funext p;exact k.map_add (x.val p) (x'.val p)
    map_smul' a x:=by funext p;exact k.map_smul a (x.val p) }
  have hker:y.ker.map E.subtype≤K∙h.nativePairRep eta u v (S.pairWord u v):=by
    rintro x ⟨z,hz,rfl⟩
    apply S.proportional_native_pair_mem_station_line h u v hm hg _ z.property
    refine Or.inr ⟨c,fun p=>?_⟩
    have he:=hAdjusted (z.val p)
    have hk:=congrFun (show y z=0 from hz) p
    change k (z.val p)=0 at hk
    rw [hk,zero_smul] at he
    exact sub_eq_zero.mp he
  have hkerdim:=Submodule.finrank_mono hker
  rw [←(Submodule.equivMapOfInjective E.subtype Subtype.val_injective y.ker).finrank_eq] at hkerdim
  have hline:Module.finrank K (K∙h.nativePairRep eta u v (S.pairWord u v))≤1 := by
    by_cases hz:h.nativePairRep eta u v (S.pairWord u v)=0
    · rw [hz,Submodule.span_zero_singleton,finrank_bot];omega
    · rw [finrank_span_singleton hz]
  have hyr:2≤Module.finrank K y.range:=by
    have hh:=LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=E) (V₂:=RowVector K) y
    omega
  let D:=(dotFunctional (v-c•u)).ker
  have hD:y.range≤D:=by
    rintro a ⟨z,rfl⟩
    have hrec:(h.nativePairRep eta u v).range≤ (rowRecip L u v).ker:=h.nativePairRep_range_le eta u v heta
    have hh:=congrArg F (show rowRecip L u v z.val=0 from hrec z.property)
    change F (∑ p,(v p•(z.val p).val.1-u p•(z.val p).val.2))=F 0 at hh
    simp only [map_sum,map_sub,map_smul,hF0,hF1,map_zero,smul_eq_mul] at hh
    change dotProduct (v-c•u) (y z)=0
    calc
      _ = ∑ p,(v p*k (z.val p)-u p*(c*k (z.val p))) := by
        change (∑ p,(v p-c*u p)*k (z.val p))=_
        apply Finset.sum_congr rfl
        intro p hp
        ring
      _=0:=hh
  have hDdim:Module.finrank K D=2:=by
    obtain ⟨a,hav,hau⟩:=h0
    have hh:dotFunctional (v-c•u) a=1:=by change dotProduct (v-c•u) a=1;rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,hav,hau,mul_zero,sub_zero]
    have hR:(dotFunctional (v-c•u)).range=⊤:=by
      apply Submodule.eq_top_of_finrank_eq
      have hm:(1:K)∈(dotFunctional (v-c•u)).range:=⟨a,hh⟩
      have hd:=Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem (1:K) _).mpr hm)
      rw [finrank_span_singleton one_ne_zero] at hd
      have hmax:=Submodule.finrank_le (dotFunctional (v-c•u)).range
      rw [Module.finrank_self] at hmax ⊢
      omega
    have hdim:=LinearMap.finrank_range_add_finrank_ker (dotFunctional (v-c•u))
    rw [hR,finrank_top,Module.finrank_self,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
    change 1+Module.finrank K D=3 at hdim
    omega
  have he:y.range=D:=Submodule.eq_of_le_of_finrank_le hD (by omega)
  have ha:S.a∈D:=by
    change dotProduct (v-c•u) S.a=0
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
    change dotProduct v S.a-(dotProduct v S.a/dotProduct u S.a)*dotProduct u S.a=0
    rw [div_mul_cancel₀ _ (S.mask_scalar_nonzero h u hm),sub_self]
  rw [←he] at ha
  obtain ⟨z,hz⟩:=ha
  obtain ⟨d,hd⟩:=z.property
  let DD:=partialFirstCond T.testCode (T.maskLin eta u) (T.maskLin eta v)
  let C0:=h.partialRepLin DD (T.maskLin eta u) (fun d hd=>hd.1)
  let C1:=h.partialRepLin DD (T.maskLin eta v) (fun d hd=>hd.2)
  have hC:C1 d-c•C0 d=S.test:=by
    ext p s
    have hh:=congrFun (hAdjusted (z.val p)) s
    have hZ:=congrFun hz p
    change k (z.val p)=S.a p at hZ
    rw [hZ] at hh
    rw [←hd] at hh
    exact hh
  have hh:=congrArg T.gammaLin hC
  rw [map_sub,map_smul] at hh
  rw [show T.gammaLin (C1 d)=T.maskLin eta v*d.val from h.partialRepLin_gamma DD (T.maskLin eta v) (fun d hd=>hd.2) d,
    show T.gammaLin (C0 d)=T.maskLin eta u*d.val from h.partialRepLin_gamma DD (T.maskLin eta u) (fun d hd=>hd.1) d] at hh
  obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord (S.word_nonzero h)
  have he0:=S.station u i
  have he1:=S.station v i
  change T.maskLin eta u i*S.word i=dotProduct u S.a*S.word i at he0
  change T.maskLin eta v i*S.word i=dotProduct v S.a*S.word i at he1
  have hmi:=mul_right_cancel₀ hi he0
  have hni:=mul_right_cancel₀ hi he1
  have hz:=congrFun hh i
  change T.maskLin eta v i*d.val i-c*(T.maskLin eta u i*d.val i)=S.word i at hz
  rw [hmi,hni] at hz
  apply hi
  rw [←hz]
  change dotProduct v S.a*d.val i-(dotProduct v S.a/dotProduct u S.a)*(dotProduct u S.a*d.val i)=0
  field_simp [S.mask_scalar_nonzero h u hm] <;> ring

#print axioms StationaryWordData.partial_aggregate_not_two
end StationaryWordData
end M3Foundation
