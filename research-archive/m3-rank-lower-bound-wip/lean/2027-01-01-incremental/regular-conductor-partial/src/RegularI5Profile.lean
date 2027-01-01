import RegularI4Profile
/-! Exact low partial-conductor profile at five omitted labels. A
station's mask is constant on its three support labels, so the local
mask-product bank projects to the same station rank. Counting its
two remaining coordinates forces old station W-rank3, whole omitted
W-rank4 and local mask-product rank5 when t_G=2. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem submodule_restriction_loss
    (N:Submodule K (I→K)) (J:Finset I):
    Module.finrank K N≤Module.finrank K (N.map (supportRestrict J))+Jᶜ.card:=by
  let L:=(supportRestrict J).domRestrict N
  let P:=(supportRestrict Jᶜ).domRestrict N
  have hi:Function.Injective (P.domRestrict L.ker):=by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hJ:i∈J
    · have h0:=congrFun (LinearMap.mem_ker.mp x.property) ⟨i,hJ⟩
      have h1:=congrFun (LinearMap.mem_ker.mp y.property) ⟨i,hJ⟩
      exact h0.trans h1.symm
    · exact congrFun he ⟨i,Finset.mem_compl.mpr hJ⟩
  have hk:=Submodule.finrank_le (P.domRestrict L.ker).range
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hk
  have hd:=L.finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at hd
  omega

theorem regular_I5_low_exact_profile
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta u0 k:Fin 3→K) (heta:eta≠0) (hk:k≠0) (hI:Fintype.card I=21)
    (hd:Module.finrank K (T.conductorD eta)=2) (ht:Module.finrank K (T.secondZ eta)=1)
    (hn:∀ i,T.maskLin eta u0 i=1)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
       (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (a r:Fin 3→K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a r)⊆(regularOutside T eta k)ᶜ)
    (h5:((regularOutside T eta k)ᶜ).card=5)
    (ht2:Module.finrank K (partialSecondConductor T eta (regularOutside T eta k))=2):
    let G:=regularOutside T eta k
    let J:=Gᶜ
    let J0:=activeSlice T (Matrix.vecMulVec a r)
    Module.finrank K (labelSpan (K:=K) T.W J0)=3∧
    Module.finrank K (labelSpan (K:=K) T.W J)=4:=by
  classical
  let G:=regularOutside T eta k
  let J:=Gᶜ
  let J0:=activeSlice T (Matrix.vecMulVec a r)
  let N:=T.testCode.map (supportRestrict J)
  change J.card=5 at h5
  change J0.card=3 at h3
  have hJne:J.Nonempty:=Finset.card_pos.mp (by omega)
  obtain ⟨y,hy,hspan,hcount⟩:=regular_partial_exact_count h eta u0 k heta hk hI hd ht hn hnz hJne
  let D:=N⊔N.map (diagMul (supportRestrict J y))
  have hs0:Module.finrank K N≤Module.finrank K D:=Submodule.finrank_mono le_sup_left
  have hs1:Module.finrank K D≤5:=by
    have hh:=Submodule.finrank_le D
    rwa [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,h5] at hh
  change Module.finrank K (partialSecondConductor T eta G)+Module.finrank K N+Module.finrank K D=1+2*J.card at hcount
  rw [ht2,h5] at hcount
  have hW:Module.finrank K (labelSpan (K:=K) T.W J)=4:=by
    rw [←literal_test_restriction_rank]
    change Module.finrank K N=4
    omega
  have hD:Module.finrank K D=5:=by omega
  let E:Finset J:=Finset.univ.filter (fun i=>i.val∈J0)
  have hc:∃ v:K,∀ i∈J0,y i=v:=by
    obtain ⟨u,rfl⟩:=hy
    exact ⟨dotProduct u a/dotProduct u0 a,fun i hi=>atom_mask_scalar h eta u0 hn a r ha hr (by simp) h3 u i hi⟩
  obtain ⟨v,hv⟩:=hc
  have hmap:D.map (supportRestrict E)=N.map (supportRestrict E):=by
    rw [show D=N⊔N.map (diagMul (supportRestrict J y)) from rfl,Submodule.map_sup]
    apply sup_eq_left.mpr
    rintro _ ⟨b,⟨a',ha',rfl⟩,rfl⟩
    refine ⟨v•a',N.smul_mem v ha',?_⟩
    funext i
    change v*a' i.val=y i.val.val*a' i.val
    rw [hv _ (Finset.mem_filter.mp i.property).2]
  have hE:E.card=3:=by
    let e:E≃J0:={
      toFun i:=⟨i.val.val,(Finset.mem_filter.mp i.property).2⟩
      invFun i:=⟨⟨i.val,hsub i.property⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property⟩⟩
      left_inv i:=by apply Subtype.ext;apply Subtype.ext;rfl
      right_inv i:=by apply Subtype.ext;rfl }
    have hh:=Fintype.card_congr e
    simpa [Fintype.card_coe,h3] using hh
  have hEc:Eᶜ.card=2:=by rw [Finset.card_compl,Fintype.card_coe,h5,hE]
  have hLoss:=submodule_restriction_loss D E
  rw [hmap,hD,hEc,literal_test_nested_restriction_rank T J J0 hsub] at hLoss
  have hle:Module.finrank K (labelSpan (K:=K) T.W J0)≤3:=by
    have hh:=finrank_range_le_card (R:=K) (fun i:J0=>T.W i.val)
    rwa [Fintype.card_coe,h3] at hh
  change 5≤Module.finrank K (labelSpan (K:=K) T.W J0)+2 at hLoss
  change Module.finrank K (labelSpan (K:=K) T.W J0)=3∧Module.finrank K (labelSpan (K:=K) T.W J)=4
  exact ⟨by omega,hW⟩

#print axioms regular_I5_low_exact_profile
end M3Atoms
