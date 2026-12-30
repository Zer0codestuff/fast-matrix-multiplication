import NormalTriplePhi
import NormalHyperplaneTerminal
/-! Native support contradiction from a small bank of lifted
coefficients. The quotient by the missing normals is treated explicitly;
no full-native rank lower is asserted for the restricted residual. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K I J : Type*} [Field K] [IsAlgClosed K] [Fintype I] [Fintype J] [DecidableEq J]

theorem vector_in_line_of_ann_pair (eta:Fin 3→K) (heta:eta≠0)
    (r:Fin 2→Fin 3→K) (hr:LinearIndependent K r)
    (hη:∀ j,dotProduct (r j) eta=0) (v:Fin 3→K)
    (hv:∀ j,dotProduct (r j) v=0) :
    v∈K∙eta := by
  classical
  by_contra hn
  obtain ⟨f,hf,hann⟩:=Submodule.exists_le_ker_of_notMem hn
  obtain ⟨s,hs⟩:=dotLin_surjective f
  have hsη:s∈(dotLin eta).ker:=by
    apply LinearMap.mem_ker.mpr
    have hh:=LinearMap.mem_ker.mp (hann (Submodule.subset_span (Set.mem_singleton_self eta)))
    rw [← hs] at hh
    change dotProduct s eta=0 at hh
    change dotProduct eta s=0
    rwa [dotProduct_comm]
  have hspan:Submodule.span K (Set.range r)=(dotLin eta).ker:=by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro x ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      change dotProduct eta (r j)=0
      rw [dotProduct_comm]
      exact hη j
    · rw [finrank_span_eq_card hr,Fintype.card_fin,normal_perp_dim_two eta heta]
  have hsg : (dotLin eta).ker≤(dotLin v).ker:=by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    change dotProduct v (r j)=0
    rw [dotProduct_comm]
    exact hv j
  have hh:=LinearMap.mem_ker.mp (hsg hsη)
  apply hf
  rw [← hs]
  change dotProduct s v=0
  change dotProduct v s=0 at hh
  simpa only [dotProduct_comm] using hh

def evalLineBank (eta a:Fin 3→K) : Submodule K (Matrix (Fin 3) (Fin 3) K) :=
  (K∙eta).comap (rightApply (S:=Fin 3) a)

theorem evalLineBank_dim_le_seven (eta a:Fin 3→K) (heta:eta≠0) (ha:a≠0) :
    Module.finrank K (evalLineBank eta a)≤7 := by
  let S:=evalLineBank eta a
  let F:=rightApply (S:=Fin 3) a
  let G:S→ₗ[K](K∙eta):=(F.domRestrict S).codRestrict _ (fun x=>x.property)
  let H:G.ker→ₗ[K]F.ker:={
    toFun x:=⟨x.val.val,LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp x.property))⟩
    map_add' x y:=rfl
    map_smul' c x:=rfl }
  have hH:Function.Injective H:=fun x y he=>Subtype.ext (Subtype.ext (congrArg (fun x:F.ker=>x.val) he))
  have hk:=LinearMap.finrank_le_finrank_of_injective hH
  have hd:=LinearMap.finrank_range_add_finrank_ker F
  rw [LinearMap.range_eq_top.mpr (rightApply_surjective a ha),finrank_top] at hd
  simp only [Module.finrank_matrix,Module.finrank_self,mul_one,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  have hr:=Submodule.finrank_le G.range
  rw [finrank_span_singleton heta] at hr
  have hG:=LinearMap.finrank_range_add_finrank_ker G
  change _+_=Module.finrank K S at hG
  change Module.finrank K S≤7
  omega

def evalPair (a b:Fin 3→K) : Matrix (Fin 3) (Fin 3) K→ₗ[K]((Fin 3→K)×(Fin 3→K)) :=
  (rightApply (S:=Fin 3) a).prod (rightApply (S:=Fin 3) b)

theorem evalPair_surjective (a b:Fin 3→K) (hli:LinearIndependent K (![a,b]:Fin 2→Fin 3→K)) :
    Function.Surjective (evalPair a b) := by
  obtain ⟨x,y,hxa,hxb,hya,hyb⟩:=dual_pair a b hli
  intro v
  refine ⟨Matrix.vecMulVec v.1 x+Matrix.vecMulVec v.2 y,?_⟩
  apply Prod.ext
  · change (Matrix.vecMulVec v.1 x+Matrix.vecMulVec v.2 y).mulVec a=v.1
    rw [Matrix.add_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,hxa,hya,op_smul_eq_smul,op_smul_eq_smul,one_smul,zero_smul,add_zero]
  · change (Matrix.vecMulVec v.1 x+Matrix.vecMulVec v.2 y).mulVec b=v.2
    rw [Matrix.add_mulVec,Matrix.vecMulVec_mulVec,Matrix.vecMulVec_mulVec,hxb,hyb,op_smul_eq_smul,op_smul_eq_smul,one_smul,zero_smul,zero_add]

theorem doubleEvalLineBank_dim_le_five
    (eta a b:Fin 3→K) (heta:eta≠0) (hli:LinearIndependent K (![a,b]:Fin 2→Fin 3→K)) :
    Module.finrank K ↥(evalLineBank eta a⊓evalLineBank eta b)≤5 := by
  let S:=evalLineBank eta a⊓evalLineBank eta b
  let F:=evalPair a b
  let G:S→ₗ[K]((K∙eta)×(K∙eta)):={
    toFun x:= (⟨x.val.mulVec a,x.property.1⟩,⟨x.val.mulVec b,x.property.2⟩)
    map_add' x y:=by
      apply Prod.ext <;> apply Subtype.ext
      · change (x.val+y.val).mulVec a=x.val.mulVec a+y.val.mulVec a
        rw [Matrix.add_mulVec]
      · change (x.val+y.val).mulVec b=x.val.mulVec b+y.val.mulVec b
        rw [Matrix.add_mulVec]
    map_smul' c x:=by
      apply Prod.ext <;> apply Subtype.ext
      · change (c • x.val).mulVec a=c • x.val.mulVec a
        rw [Matrix.smul_mulVec]
      · change (c • x.val).mulVec b=c • x.val.mulVec b
        rw [Matrix.smul_mulVec] }
  have hG0(x:G.ker):x.val.val∈F.ker:=by
    have hh:=LinearMap.mem_ker.mp x.property
    apply LinearMap.mem_ker.mpr
    exact Prod.ext (congrArg (fun z:(K∙eta)×(K∙eta)=>z.1.val) hh)
      (congrArg (fun z:(K∙eta)×(K∙eta)=>z.2.val) hh)
  let H:G.ker→ₗ[K]F.ker:={
    toFun x:=⟨x.val.val,hG0 x⟩
    map_add' x y:=rfl
    map_smul' c x:=rfl }
  have hH:Function.Injective H:=fun x y he=>Subtype.ext (Subtype.ext (congrArg (fun x:F.ker=>x.val) he))
  have hk:=LinearMap.finrank_le_finrank_of_injective hH
  have hd:=LinearMap.finrank_range_add_finrank_ker F
  rw [LinearMap.range_eq_top.mpr (evalPair_surjective a b hli),finrank_top] at hd
  simp only [Module.finrank_prod,Module.finrank_matrix,Module.finrank_self,mul_one,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  have hr:=Submodule.finrank_le G.range
  simp only [Module.finrank_prod,finrank_span_singleton heta] at hr
  have hG:=LinearMap.finrank_range_add_finrank_ker G
  change _+_=Module.finrank K S at hG
  change Module.finrank K S≤5
  omega

theorem MatrixTape.RestrictedExact.normal_lifted_support_not_small
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N))
    (D:NormalComplement (J:=J) N)
    (eta w:Fin 3→K) (hw:w≠0)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B∈normalTests N,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (S:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (hd:Module.finrank K ↥(S⊔N)≤8)
    (hS:∀ i,T.maskLin eta w i≠0→(T.liftNormal D).V i∈S) : False := by
  classical
  have hh:=normalTests_finrank (S⊔N)
  simp only [Fintype.card_fin] at hh
  have hB0:normalTests (S⊔N)≠⊥:=by
    intro he
    rw [he,finrank_bot] at hh
    omega
  obtain ⟨B,hB,hBne⟩:=(normalTests (S⊔N)).ne_bot_iff.mp hB0
  have hBN:B∈normalTests N:=by
    apply (mem_normalTests N B).mpr
    intro V hV
    exact (mem_normalTests (S⊔N) B).mp hB V ((le_sup_right : N≤S⊔N) hV)
  apply hBne
  apply hnz w hw B hBN
  intro i
  by_cases hi:T.maskLin eta w i=0
  · rw [hi,zero_mul]
  · have hb:(T.liftNormal D).beta B i=0:=(mem_normalTests (S⊔N) B).mp hB _ ((le_sup_left : S≤S⊔N) (hS i hi))
    have he: (T.liftNormal D).beta B i=T.beta B i:=by
      change tracePairLin B (D.project (T.V i))=tracePairLin B (T.V i)
      exact D.trace_project B hBN (T.V i)
    rw [← he,hb,mul_zero]

#print axioms evalLineBank_dim_le_seven
#print axioms doubleEvalLineBank_dim_le_five
#print axioms MatrixTape.RestrictedExact.normal_lifted_support_not_small
end M3Foundation
