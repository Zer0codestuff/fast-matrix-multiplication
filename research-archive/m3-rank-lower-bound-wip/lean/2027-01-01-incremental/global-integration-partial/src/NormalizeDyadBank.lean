import DistinctChartCoordinates

/-! Gauge arbitrary zero-free five-dimensional dyad families to the
elementary normalized diagonal/ones chart. -/
open scoped BigOperators Matrix
namespace M3Integration
open Module M3Foundation M3Native
variable {K J:Type*} [Field K] [IsAlgClosed K] [Fintype J] [DecidableEq J]

theorem range_span_selected {X:Type*} [AddCommGroup X] [Module K X]
    {n:Nat} (a:J→X) (f:Fin n→J) :
    Submodule.span K (Set.range (fun i=>a (f i))) =
      Submodule.span K (Set.range (fun j:{j // j∈Finset.univ.image f}=>a j.val)) := by
  classical
  congr 1
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩,rfl⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp j.property
    exact ⟨i,congrArg a hi⟩

theorem three_selected_independent {X:Type*} [AddCommGroup X] [Module K X] [Module.Finite K X]
    (a:J→X) (haRank:∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)))
    (f:Fin 3→J) (hf:Function.Injective f) :
    LinearIndependent K (fun i=>a (f i)) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change Fintype.card (Fin 3)≤Module.finrank K (Submodule.span K (Set.range fun i=>a (f i)))
  rw [range_span_selected a f,Fintype.card_fin]
  have hh:=haRank (Finset.univ.image f)
  rwa [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin,min_self] at hh

theorem five_selected_dyad_independent (a b:J→Fin 3→K)
    (haRank:∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)))
    (hbRank:∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>b j.val)))
    (f:Fin 5→J) (hf:Function.Injective f) :
    LinearIndependent K (fun i=>Matrix.vecMulVec (a (f i)) (b (f i))) := by
  classical
  apply small_dyad_independent _ _ (by decide)
  · intro H
    let H':Finset J:=H.map ⟨f,hf⟩
    have he : Set.range (fun j:{j // j∈H}=>a (f j.val))=
        Set.range (fun j:{j // j∈H'}=>a j.val) := by
      ext v
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨⟨f j.val,Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩⟩,rfl⟩
      · rintro ⟨j,rfl⟩
        obtain ⟨i,hi,he⟩:=Finset.mem_map.mp j.property
        exact ⟨⟨i,hi⟩,congrArg a he⟩
    rw [he]
    simpa [H'] using haRank H'
  · intro H
    let H':Finset J:=H.map ⟨f,hf⟩
    have he : Set.range (fun j:{j // j∈H}=>b (f j.val))=
        Set.range (fun j:{j // j∈H'}=>b j.val) := by
      ext v
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨⟨f j.val,Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩⟩,rfl⟩
      · rintro ⟨j,rfl⟩
        obtain ⟨i,hi,he⟩:=Finset.mem_map.mp j.property
        exact ⟨⟨i,hi⟩,congrArg b he⟩
    rw [he]
    simpa [H'] using hbRank H'

theorem basis_coordinate_nonzero_outside
    (a:J→Fin 3→K)
    (haRank:∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)))
    (e:Fin 3→J) (he:Function.Injective e)
    (B:Basis (Fin 3) K (Fin 3→K)) (hB:∀ i,B i=a (e i))
    (j:J) (hj:∀ i:Fin 3,j≠e i) (p:Fin 3) :
    B.equivFun (a j) p≠0 := by
  classical
  intro hz
  have hz':B.repr (a j) p=0 := by simpa [Basis.equivFun_apply] using hz
  let q:Fin 3:=p+1
  let r:Fin 3:=p+2
  have hqr:q≠r := by fin_cases p <;> decide
  let f:Fin 3→J:=![e q,e r,j]
  have hf:Function.Injective f := by
    intro i k hh
    fin_cases i <;> fin_cases k <;> try rfl
    · exact False.elim (hqr (he hh))
    · exact False.elim (hj q hh.symm)
    · exact False.elim (hqr (he hh.symm))
    · exact False.elim (hj r hh.symm)
    · exact False.elim (hj q hh)
    · exact False.elim (hj r hh)
  have hli:=three_selected_independent a haRank f hf
  let c:Fin 3→K:=![B.repr (a j) q,B.repr (a j) r,-1]
  have hsum:=B.sum_repr (a j)
  simp_rw [hB] at hsum
  have heq:B.repr (a j) q • a (e q)+B.repr (a j) r • a (e r)=a j := by
    rw [Fin.sum_univ_three] at hsum
    fin_cases p
    · change B.repr (a j) 0=0 at hz'
      rw [hz',zero_smul,zero_add] at hsum
      exact hsum
    · change B.repr (a j) 1=0 at hz'
      rw [hz',zero_smul,add_zero] at hsum
      change B.repr (a j) 2 • a (e 2)+B.repr (a j) 0 • a (e 0)=a j
      rwa [add_comm]
    · change B.repr (a j) 2=0 at hz'
      rw [hz',zero_smul,add_zero] at hsum
      exact hsum
  have hrel : ∑ i,c i • a (f i)=0 := by
    rw [Fin.sum_univ_three]
    change B.repr (a j) q • a (e q)+B.repr (a j) r • a (e r)+(-1:K) • a j=0
    rw [heq,neg_one_smul,add_neg_cancel]
  have h0:=Fintype.linearIndependent_iff.mp hli c hrel 2
  exact neg_ne_zero.mpr one_ne_zero h0

theorem normalized_chart_of_MDS_seven
    (a b:J→Fin 3→K)
    (ha:∀ j,a j≠0) (hb:∀ j,b j≠0)
    (hDistinct:∀ j k,j≠k→Matrix.vecMulVec (a k) (b k)∉K∙Matrix.vecMulVec (a j) (b j))
    (haRank:∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)))
    (hbRank:∀ H:Finset J,min 3 H.card≤Module.finrank K
      (Submodule.span K (Set.range fun j:{j // j∈H}=>b j.val)))
    (hspan:Module.finrank K (Submodule.span K
      (Set.range fun j=>Matrix.vecMulVec (a j) (b j)))=5)
    (hcount:7≤Fintype.card J) :
    ∃ L R:(Fin 3→K)≃ₗ[K](Fin 3→K),∃ f:Fin 5→J,
      let W':=(Submodule.span K (Set.range fun j=>Matrix.vecMulVec (a j) (b j))).map (dyadGauge L R).toLinearMap
      let x:=L (a (f 4))
      let y:=R (b (f 4))
      Module.finrank K W'=5 ∧
      (∀ M:MatThree K,(∀ i j,i≠j→M i j=0)→M∈W') ∧
      (∀ l m,offPencil x y l m∈W') ∧
      (∀ l m,cycleDifference (offPencil x y l m)=0) ∧
      (∀ l m:K,(∀ i j:Fin 3,i≠j→ offPencil x y l m i j=0)→l=0 ∧ m=0) ∧
      (∀ i,x i≠0) ∧ (∀ i,y i≠0) ∧ Function.Injective x ∧ Function.Injective y := by
  classical
  let W:=Submodule.span K (Set.range fun j=>Matrix.vecMulVec (a j) (b j))
  let f:Fin 5→J:=fun i=>(Fintype.equivFin J).symm (Fin.castLE (by omega:5≤Fintype.card J) i)
  have hf:Function.Injective f :=
    (Fintype.equivFin J).symm.injective.comp (Fin.castLEEmb (by omega:5≤Fintype.card J)).injective
  let e:Fin 3→J:=fun i=>f (Fin.castLE (by decide:3≤5) i)
  have he:Function.Injective e:=hf.comp (Fin.castLEEmb (by decide:3≤5)).injective
  have haLI:=three_selected_independent a haRank e he
  have hbLI:=three_selected_independent b hbRank e he
  have haSpan:Submodule.span K (Set.range fun i=>a (e i))=⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,finrank_span_eq_card haLI,Fintype.card_fin]
  have hbSpan:Submodule.span K (Set.range fun i=>b (e i))=⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,finrank_span_eq_card hbLI,Fintype.card_fin]
  let A:=Basis.mk haLI (by rw [haSpan])
  let B:=Basis.mk hbLI (by rw [hbSpan])
  have hA (i:Fin 3):A i=a (e i):=Basis.mk_apply _ _ _
  have hB (i:Fin 3):B i=b (e i):=Basis.mk_apply _ _ _
  have h3out (i:Fin 3):f 3≠e i := by
    intro h
    have hh:=hf h
    change (3:Fin 5)=Fin.castLE (by decide:3≤5) i at hh
    have he:=congrArg Fin.val hh
    change (3:Nat)=i.val at he
    have hi:=i.isLt
    omega
  let u:=A.equivFun (a (f 3))
  let v:=B.equivFun (b (f 3))
  have hu:∀ p,u p≠0:=basis_coordinate_nonzero_outside a haRank e he A hA (f 3) h3out
  have hv:∀ p,v p≠0:=basis_coordinate_nonzero_outside b hbRank e he B hB (f 3) h3out
  let L:=A.equivFun.trans (diagonalGauge u hu)
  let R:=B.equivFun.trans (diagonalGauge v hv)
  let a':J→Fin 3→K:=fun j=>L (a j)
  let b':J→Fin 3→K:=fun j=>R (b j)
  let W':=W.map (dyadGauge L R).toLinearMap
  have hW':Module.finrank K W'=5 := by
    rw [←(Submodule.equivMapOfInjective _ (dyadGauge L R).injective W).finrank_eq]
    exact hspan
  have hw' (j:J):Matrix.vecMulVec (a' j) (b' j)∈W' := by
    refine ⟨Matrix.vecMulVec (a j) (b j),Submodule.subset_span ⟨j,rfl⟩,?_⟩
    exact dyadGauge_outer L R _ _
  let c:Fin 3→K:=fun p=>(u p)⁻¹*(v p)⁻¹
  have hc (p:Fin 3):c p≠0:=mul_ne_zero (inv_ne_zero (hu p)) (inv_ne_zero (hv p))
  have hdiag (p:Fin 3) :
      Matrix.vecMulVec (a' (f (Fin.castLE (by decide:3≤5) p)))
        (b' (f (Fin.castLE (by decide:3≤5) p)))=c p • diagUnit p := by
    have hA' : A.equivFun (a (e p))=Pi.single p 1 := by
      rw [←hA]
      funext q
      rw [Basis.equivFun_self]
      simp [Pi.single_apply,eq_comm]
    have hB' : B.equivFun (b (e p))=Pi.single p 1 := by
      rw [←hB]
      funext q
      rw [Basis.equivFun_self]
      simp [Pi.single_apply,eq_comm]
    change Matrix.vecMulVec (diagonalGauge u hu (A.equivFun (a (e p))))
      (diagonalGauge v hv (B.equivFun (b (e p))))=_
    rw [hA',hB',diagonalGauge_single,diagonalGauge_single]
    ext i j
    simp [diagUnit,Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,c]
    ring
  have hones:Matrix.vecMulVec (a' (f 3)) (b' (f 3))=Matrix.vecMulVec 1 1 := by
    change Matrix.vecMulVec (diagonalGauge u hu u) (diagonalGauge v hv v)=_
    rw [diagonalGauge_vec,diagonalGauge_vec]
  have hli := five_selected_dyad_independent a b haRank hbRank f hf
  have hli' : LinearIndependent K (fun z=>Matrix.vecMulVec (a' (f z)) (b' (f z))) := by
    have hh:=hli.map' (dyadGauge L R).toLinearMap (LinearMap.ker_eq_bot.mpr (dyadGauge L R).injective)
    convert hh using 1
    funext z
    exact (dyadGauge_outer L R _ _).symm
  have hDistinct' (j k:J) (hjk:j≠k):
      Matrix.vecMulVec (a' k) (b' k)∉K∙Matrix.vecMulVec (a' j) (b' j) := by
    intro H
    obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp H
    apply hDistinct j k hjk
    refine Submodule.mem_span_singleton.mpr ⟨z,?_⟩
    apply (dyadGauge L R).injective
    rw [map_smul,dyadGauge_outer,dyadGauge_outer]
    exact hz
  have hnz (j:J) (hj:∀ p:Fin 3,j≠f (Fin.castLE (by decide:3≤5) p)) (p q:Fin 3) (hpq:p≠q):
      a' j p*b' j q≠0 := by
    have h1:=basis_coordinate_nonzero_outside a haRank e he A hA j hj p
    have h2:=basis_coordinate_nonzero_outside b hbRank e he B hB j hj q
    change (u p)⁻¹*A.equivFun (a j) p*((v q)⁻¹*B.equivFun (b j) q)≠0
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (hu p)) h1) (mul_ne_zero (inv_ne_zero (hv q)) h2)
  have h4out (i:Fin 3):f 4≠e i := by
    intro h
    have hh:=hf h
    change (4:Fin 5)=Fin.castLE (by decide:3≤5) i at hh
    have he:=congrArg Fin.val hh
    change (4:Nat)=i.val at he
    have hi:=i.isLt
    omega
  have haxisA (p:Fin 3):a' (e p)=(u p)⁻¹ • Pi.single p 1 := by
    have hA' : A.equivFun (a (e p))=Pi.single p 1 := by
      rw [←hA]
      funext q
      rw [Basis.equivFun_self]
      simp [Pi.single_apply,eq_comm]
    change diagonalGauge u hu (A.equivFun (a (e p)))=_
    rw [hA',diagonalGauge_single]
  have haxisB (p:Fin 3):b' (e p)=(v p)⁻¹ • Pi.single p 1 := by
    have hB' : B.equivFun (b (e p))=Pi.single p 1 := by
      rw [←hB]
      funext q
      rw [Basis.equivFun_self]
      simp [Pi.single_apply,eq_comm]
    change diagonalGauge v hv (B.equivFun (b (e p)))=_
    rw [hB',diagonalGauge_single]
  have honeA:a' (f 3)=1:=diagonalGauge_vec u hu
  have honeB:b' (f 3)=1:=diagonalGauge_vec v hv
  have hLIa (p:Fin 3):LinearIndependent K
      (![ (u p)⁻¹ • Pi.single p (1:K),(1:Fin 3→K),a' (f 4) ]:Fin 3→Fin 3→K) := by
    let g:Fin 3→J:=![e p,f 3,f 4]
    have hg:Function.Injective g := by
      intro i j hh
      fin_cases i <;> fin_cases j <;> try rfl
      · exact False.elim (h3out p hh.symm)
      · exact False.elim (h4out p hh.symm)
      · exact False.elim (h3out p hh)
      · have he':(3:Fin 5)=4:=hf hh
        exact False.elim ((by decide:(3:Fin 5)≠4) he')
      · exact False.elim (h4out p hh)
      · have he':(4:Fin 5)=3:=hf hh
        exact False.elim ((by decide:(4:Fin 5)≠3) he')
    have hli:=three_selected_independent a haRank g hg
    have hh:=hli.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)
    convert hh using 1
    funext j
    fin_cases j
    · exact (haxisA p).symm
    · exact honeA.symm
    · rfl
  have hLIb (p:Fin 3):LinearIndependent K
      (![ (v p)⁻¹ • Pi.single p (1:K),(1:Fin 3→K),b' (f 4) ]:Fin 3→Fin 3→K) := by
    let g:Fin 3→J:=![e p,f 3,f 4]
    have hg:Function.Injective g := by
      intro i j hh
      fin_cases i <;> fin_cases j <;> try rfl
      · exact False.elim (h3out p hh.symm)
      · exact False.elim (h4out p hh.symm)
      · exact False.elim (h3out p hh)
      · have he':(3:Fin 5)=4:=hf hh
        exact False.elim ((by decide:(3:Fin 5)≠4) he')
      · exact False.elim (h4out p hh)
      · have he':(4:Fin 5)=3:=hf hh
        exact False.elim ((by decide:(4:Fin 5)≠3) he')
    have hli:=three_selected_independent b hbRank g hg
    have hh:=hli.map' R.toLinearMap (LinearMap.ker_eq_bot.mpr R.injective)
    convert hh using 1
    funext j
    fin_cases j
    · exact (haxisB p).symm
    · exact honeB.symm
    · rfl
  have hxi:=normalized_fifth_injective (a' (f 4)) (fun p=>(u p)⁻¹) (fun p=>inv_ne_zero (hu p)) hLIa
  have hyi:=normalized_fifth_injective (b' (f 4)) (fun p=>(v p)⁻¹) (fun p=>inv_ne_zero (hv p)) hLIb
  have hx (i:Fin 3):a' (f 4) i≠0 := by
    exact (mul_ne_zero_iff.mp (hnz (f 4) h4out i (i+1) (by fin_cases i <;> decide))).1
  have hy (i:Fin 3):b' (f 4) i≠0 := by
    exact (mul_ne_zero_iff.mp (hnz (f 4) h4out (i+1) i (by fin_cases i <;> decide))).2
  obtain ⟨hD,hP,hC,hI⟩:=normalized_chart_pencil_if_seven W' hW' a' b' hw' f hf c hc hdiag hones hli' hDistinct' hnz hcount
  exact ⟨L,R,f,hW',hD,hP,hC,hI,hx,hy,hxi,hyi⟩

theorem normalized_chart_of_zeroFree_seven
    (a b:J→Fin 3→K)
    (ha:∀ j,a j≠0) (hb:∀ j,b j≠0)
    (hDistinct:∀ j k,j≠k→Matrix.vecMulVec (a k) (b k)∉K∙Matrix.vecMulVec (a j) (b j))
    (hz:∀ x y:Fin 3→K,x≠0→y≠0→evalBank a x*evalBank b y≠0)
    (hspan:Module.finrank K (Submodule.span K
      (Set.range fun j=>Matrix.vecMulVec (a j) (b j)))=5)
    (hcount:7≤Fintype.card J) :
    ∃ L R:(Fin 3→K)≃ₗ[K](Fin 3→K),∃ f:Fin 5→J,
      let W':=(Submodule.span K (Set.range fun j=>Matrix.vecMulVec (a j) (b j))).map (dyadGauge L R).toLinearMap
      let x:=L (a (f 4))
      let y:=R (b (f 4))
      Module.finrank K W'=5 ∧
      (∀ M:MatThree K,(∀ i j,i≠j→M i j=0)→M∈W') ∧
      (∀ l m,offPencil x y l m∈W') ∧
      (∀ l m,cycleDifference (offPencil x y l m)=0) ∧
      (∀ l m:K,(∀ i j:Fin 3,i≠j→ offPencil x y l m i j=0)→l=0 ∧ m=0) ∧
      (∀ i,x i≠0) ∧ (∀ i,y i≠0) ∧ Function.Injective x ∧ Function.Injective y := by
  have hcode:Module.finrank K (dyadCode a b)=5 := by rw [dyadCode_rank_eq_span,hspan]
  obtain ⟨_,_,haRank,hbRank⟩:=zeroFree_dyad_MDS a b (by decide) (by decide) hcode ha hb hDistinct hz
  exact normalized_chart_of_MDS_seven a b ha hb hDistinct haRank hbRank hspan hcount

theorem normalized_finite_bound_of_zeroFree
    (a b:J→Fin 3→K)
    (ha:∀ j,a j≠0) (hb:∀ j,b j≠0)
    (hDistinct:∀ j k,j≠k→Matrix.vecMulVec (a k) (b k)∉K∙Matrix.vecMulVec (a j) (b j))
    (hz:∀ x y:Fin 3→K,x≠0→y≠0→evalBank a x*evalBank b y≠0)
    (hspan:Module.finrank K (Submodule.span K
      (Set.range fun j=>Matrix.vecMulVec (a j) (b j)))=5)
    (hfinite:(rankOneLines (Submodule.span K
      (Set.range fun j=>Matrix.vecMulVec (a j) (b j)))).Finite) :
    Fintype.card J≤6 := by
  by_contra hn
  obtain ⟨L,R,f,hW',hD,hP,hC,hI,_,_,_,_⟩ :=
    normalized_chart_of_zeroFree_seven a b ha hb hDistinct hz hspan (by omega)
  exact normalizedBank_infiniteRankOneLines _ hD _ _ hP hC hI
    (dyadGauge_finite_lines L R _ hfinite)

#print axioms three_selected_independent
#print axioms five_selected_dyad_independent
#print axioms basis_coordinate_nonzero_outside
#print axioms normalized_chart_of_MDS_seven
#print axioms normalized_chart_of_zeroFree_seven
#print axioms normalized_finite_bound_of_zeroFree
end M3Integration
