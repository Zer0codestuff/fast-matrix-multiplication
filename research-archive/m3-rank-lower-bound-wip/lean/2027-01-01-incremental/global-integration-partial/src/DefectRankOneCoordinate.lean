import DefectNormalReduction

/-! A six-dimensional enlarged physical test bank has one extra
quotient coordinate. Every literal row defect therefore has the
same inner-column coefficient word, without a group averaging. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem defectRowQuotient_rankOne
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (a0:Fin 3→K) (V0:MatThree K)
    (hD:Module.finrank K (defectDyadSpace E a0 V0)=6)
    (q0:Fin 3) (hbad:Matrix.vecMulVec a0 (fun s=>V0 q0 s)∉E) :
    ∃ (Z:MatThree K) (ell:Fin 3→K),Z∉E∧ell≠0∧
      ∀ q:Fin 3,Matrix.vecMulVec a0 (fun s=>V0 q s)-ell q • Z∈E := by
  let D:=defectDyadSpace E a0 V0
  change Module.finrank K D=6 at hD
  let f:D→ₗ[K]((MatThree K)⧸E):=E.mkQ.domRestrict D
  have hED:E≤D:=le_sup_left
  let g:f.ker→ₗ[K]E:=
    { toFun := fun X=>⟨X.val.val,by
        have h:X.val.val∈E.mkQ.ker:=X.property
        rwa [Submodule.ker_mkQ] at h⟩
      map_add' := fun X Y=>Subtype.ext rfl
      map_smul' := fun c X=>Subtype.ext rfl }
  have hgi:Function.Injective g:=fun X Y h=>Subtype.ext (Subtype.ext (congrArg (fun z:E=>z.val) h))
  have hgs:Function.Surjective g := by
    intro X
    let x:D:=⟨X.val,hED X.property⟩
    have hx:x∈f.ker:=by
      change X.val∈E.mkQ.ker
      rw [Submodule.ker_mkQ]
      exact X.property
    exact ⟨⟨x,hx⟩,rfl⟩
  have hker:Module.finrank K f.ker=5:=by
    rw [(LinearEquiv.ofBijective g ⟨hgi,hgs⟩).finrank_eq,he]
  have hdim:=f.finrank_range_add_finrank_ker
  change Module.finrank K f.range+Module.finrank K f.ker=Module.finrank K D at hdim
  have hr:Module.finrank K f.range=1:=by rw [hker,hD] at hdim;omega
  let Z:=Matrix.vecMulVec a0 (fun s=>V0 q0 s)
  have hZ:Z∈D:=(show Submodule.span K (Set.range fun q:Fin 3=>Matrix.vecMulVec a0 (fun s=>V0 q s))≤D from le_sup_right) (Submodule.subset_span ⟨q0,rfl⟩)
  have hZ0:E.mkQ Z≠0 := by
    intro h
    apply hbad
    have hh:Z∈E.mkQ.ker:=h
    rwa [Submodule.ker_mkQ] at hh
  have hmem:E.mkQ Z∈f.range:=⟨⟨Z,hZ⟩,rfl⟩
  have hspan:f.range=K∙E.mkQ Z := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)
    rw [finrank_span_singleton hZ0,hr]
  have hex(q:Fin 3):∃ c:K,Matrix.vecMulVec a0 (fun s=>V0 q s)-c • Z∈E := by
    let Y:=Matrix.vecMulVec a0 (fun s=>V0 q s)
    have hY:Y∈D:=(show Submodule.span K (Set.range fun q:Fin 3=>Matrix.vecMulVec a0 (fun s=>V0 q s))≤D from le_sup_right) (Submodule.subset_span ⟨q,rfl⟩)
    have hh:E.mkQ Y∈f.range:=⟨⟨Y,hY⟩,rfl⟩
    rw [hspan] at hh
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hh
    refine ⟨c,?_⟩
    rw [←Submodule.ker_mkQ E,LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero]
    exact hc.symm
  choose ell hell using hex
  have he0:ell≠0 := by
    intro h
    have hh:=hell q0
    rw [show ell q0=0 from congrFun h q0,zero_smul,sub_zero] at hh
    exact hbad hh
  exact ⟨Z,ell,hbad,he0,hell⟩

theorem literal_defect_rowCoordinate
    (E:Submodule K (MatThree K)) (a0 a:Fin 3→K) (V0 V:MatThree K)
    (k:K) (Z:MatThree K) (ell:Fin 3→K)
    (hProj:∀ q:Fin 3,Matrix.vecMulVec a (fun s=>V q s)-
      k • Matrix.vecMulVec a0 (fun s=>V0 q s)∈E)
    (hZ:∀ q:Fin 3,Matrix.vecMulVec a0 (fun s=>V0 q s)-ell q • Z∈E) :
    ∀ q:Fin 3,Matrix.vecMulVec a (fun s=>V q s)-(k*ell q) • Z∈E := by
  intro q
  have hh:=E.add_mem (hProj q) (E.smul_mem k (hZ q))
  convert hh using 1
  rw [smul_sub,smul_smul]
  abel

theorem literal_rows_in_defectDyadSpace
    (E:Submodule K (MatThree K)) (a0 a:Fin 3→K) (V0 V:MatThree K)
    (k:K)
    (hProj:∀ q:Fin 3,Matrix.vecMulVec a (fun s=>V q s)-
      k • Matrix.vecMulVec a0 (fun s=>V0 q s)∈E) :
    ∀ q:Fin 3,Matrix.vecMulVec a (fun s=>V q s)∈defectDyadSpace E a0 V0 := by
  intro q
  have h0:Matrix.vecMulVec a (fun s=>V q s)-k • Matrix.vecMulVec a0 (fun s=>V0 q s)∈defectDyadSpace E a0 V0 :=
    (show E≤defectDyadSpace E a0 V0 from le_sup_left) (hProj q)
  have h1:Matrix.vecMulVec a0 (fun s=>V0 q s)∈defectDyadSpace E a0 V0 :=
    (show Submodule.span K (Set.range fun q:Fin 3=>Matrix.vecMulVec a0 (fun s=>V0 q s))≤defectDyadSpace E a0 V0 from le_sup_right) (Submodule.subset_span ⟨q,rfl⟩)
  have h:=(defectDyadSpace E a0 V0).add_mem h0 ((defectDyadSpace E a0 V0).smul_mem k h1)
  simpa only [sub_add_cancel] using h

set_option pp.fullNames true
#print axioms defectRowQuotient_rankOne
#print axioms literal_defect_rowCoordinate
#print axioms literal_rows_in_defectDyadSpace
end M3Integration
