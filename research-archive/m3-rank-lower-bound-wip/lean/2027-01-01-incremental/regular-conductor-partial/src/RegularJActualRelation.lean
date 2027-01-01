import RegularJLiteralGeometry
import RegularRightProbe
/-! Lift a nonzero common-zero J literal relation to a physical A
matrix using exact D8 kernel. Its physical row annihilates the
old station, by native arbitrary B=k⊗s and the exact pure intersection. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def extendJToG (G J:Finset I) : (J→K)→ₗ[K](G→K) where
  toFun x:=fun i=>if hi:i.val∈J then x ⟨i.val,hi⟩ else 0
  map_add' x y:=by funext i;by_cases hi:i.val∈J <;> simp [hi]
  map_smul' t x:=by funext i;by_cases hi:i.val∈J <;> simp [hi]

theorem extendJToG_injective (G J:Finset I) (hJG:J⊆G):Function.Injective (extendJToG (K:=K) G J):=by
  intro x y he
  funext j
  have hh:=congrFun he (⟨j.val,hJG j.property⟩:G)
  simpa [extendJToG,j.property] using hh

theorem RegularResponseRows.literal_projection_outer_value
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (u:Fin 2×Fin 3→K) (v:Fin 3→K) :
    literalRightProbeMap c.f c.g (Matrix.vecMulVec u v)=Matrix.vecMulVec u (c.project v):=by
  change Matrix.vecMulVec u v*literalRightProbeMatrix c.f c.g=_
  rw [Matrix.vecMulVec_mul]
  ext p q
  fin_cases q <;> simp [literalRightProbeMatrix,RegularResponseRows.project,Matrix.vecMul,Matrix.vecMulVec_apply,dotProduct,mul_comm]

theorem RegularResponseRows.J_literal_alpha_relation
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (G J:Finset I) (hJG:J⊆G) (hJ:J.card=3)
    (axes:Fin 2→Fin 3) (k:Fin 3→K)
    (hker:(literalDMap T G axes k).ker=(retainedAlphaLin T G).range)
    (hinj:Function.Injective ((literalRightProbeMap c.f c.g).domRestrict (literalDMap T G axes k).range))
    (hLine:Module.finrank K ((labelSpan (K:=K) T.W J).map (dropResponseRows axes))=1) :
    ∃ C:Matrix (Fin 3) (Fin 3) K,C≠0∧(∀ i∈G,i∉J→T.alpha C i=0):=by
  classical
  let D:=literalDMap T G axes k
  let P:=literalRightProbeMap c.f c.g
  let F:=D.comp (extendJToG (K:=K) G J)
  let X:=(labelSpan (K:=K) T.W J).map (dropResponseRows axes)
  have hX:Module.finrank K X=1:=hLine
  have hD:(P.comp F).range≤columnBank (Q:=Fin 2) X:=by
    rintro _ ⟨x,rfl⟩
    change P (D ((extendJToG G J) x))∈_
    change P (∑ i:G,((extendJToG G J) x i)•Matrix.vecMulVec (dropResponseRows axes (T.W i.val)) ((T.V i.val).mulVec k))∈_
    rw [map_sum]
    apply Submodule.sum_mem
    intro i hi
    rw [map_smul]
    by_cases hI:i.val∈J
    · apply Submodule.smul_mem
      rw [c.literal_projection_outer_value]
      intro q
      have hm:dropResponseRows axes (T.W i.val)∈X:=⟨T.W i.val,Submodule.subset_span ⟨⟨i.val,hI⟩,rfl⟩,rfl⟩
      rw [show (fun p=>Matrix.vecMulVec (dropResponseRows axes (T.W i.val)) (c.project ((T.V i.val).mulVec k)) p q)=(c.project ((T.V i.val).mulVec k) q)•dropResponseRows axes (T.W i.val) by funext p;simp [Matrix.vecMulVec_apply,mul_comm]]
      exact X.smul_mem _ hm
    · rw [show (extendJToG G J x i)=0 by simp [extendJToG,hI],zero_smul]
      exact Submodule.zero_mem _
  have hd:=Submodule.finrank_mono hD
  rw [columnBank_finrank,hX,Fintype.card_fin] at hd
  have hF:F.range≤D.range:=by rintro _ ⟨x,rfl⟩;exact ⟨_,rfl⟩
  have hPi:Function.Injective (P.domRestrict F.range):=by
    intro x y he
    apply Subtype.ext
    have hh: (⟨x.val,hF x.property⟩:D.range)=⟨y.val,hF y.property⟩:=hinj he
    exact congrArg (fun z:D.range=>z.val) hh
  have hp:Module.finrank K F.range=Module.finrank K (P.comp F).range:=by
    have hq:=LinearMap.finrank_range_of_inj hPi
    rw [LinearMap.range_domRestrict,←LinearMap.range_comp] at hq
    exact hq.symm
  have hFdim:=F.finrank_range_add_finrank_ker
  rw [hp,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hJ] at hFdim
  have hFnon:F.ker≠⊥:=by intro he;rw [he,finrank_bot] at hFdim;omega
  obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff _).mp hFnon
  have hK:(extendJToG G J x)∈D.ker:=hx
  change (extendJToG G J x)∈(literalDMap T G axes k).ker at hK
  rw [hker] at hK
  obtain ⟨C,hC⟩:=hK
  refine ⟨C,?_,fun i hi hnot=>?_⟩
  · intro hz
    rw [hz,map_zero] at hC
    exact hx0 (extendJToG_injective G J hJG (hC.symm.trans (map_zero (extendJToG G J)).symm))
  · have hh:=congrFun hC (⟨i,hi⟩:G)
    change T.alpha C i=(extendJToG G J x) ⟨i,hi⟩ at hh
    simpa [extendJToG,hnot] using hh

theorem literal_supported_relation_ann_station
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (hJG:J⊆G) (a k:Fin 3→K) (hk:k≠0) (axes:Fin 2→Fin 3) (haxes:∀ j,k (axes j)=0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hPure:(labelSpan (K:=K) T.W J)⊓(dropResponseRows axes).ker=pureStationPlane a k)
    (A:Matrix (Fin 3) (Fin 3) K) (hA:∀ i∈G,i∉J→T.alpha A i=0) : A.mulVec a=0:=by
  classical
  have hAll(s:Fin 3→K):Matrix.vecMulVec k (Matrix.vecMul s A)∈labelSpan (K:=K) T.W J:=by
    rw [←literal_alpha_native_outer h G k s hV A]
    apply Submodule.sum_mem
    intro i hi
    by_cases hI:i.val∈J
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val,hI⟩,rfl⟩)
    · rw [hA i.val i.property hI,zero_mul,zero_smul]
      exact Submodule.zero_mem _
  funext p
  let s:=unitVec (K:=K) p
  have hh:Matrix.vecMulVec k (Matrix.vecMul s A)∈(labelSpan (K:=K) T.W J)⊓(dropResponseRows axes).ker:=by
    refine ⟨hAll s,?_⟩
    apply LinearMap.mem_ker.mpr
    funext j
    change k (axes j.1)*(Matrix.vecMul s A) j.2=0
    rw [haxes,zero_mul]
  rw [hPure] at hh
  obtain ⟨r,hr,he⟩:=hh
  have heq:r=Matrix.vecMul s A:=outer_left_injective k hk he
  have ha:dotProduct a r=0:=hr
  rw [heq,dotProduct_comm,←Matrix.dotProduct_mulVec] at ha
  simpa [s,unitVec,dotProduct_single_one] using ha

#print axioms RegularResponseRows.J_literal_alpha_relation
#print axioms literal_supported_relation_ann_station
end M3Atoms
