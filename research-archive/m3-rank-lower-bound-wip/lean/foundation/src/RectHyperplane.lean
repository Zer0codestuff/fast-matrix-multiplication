import RectRankOneNormal
/-! Complete native rectangular hyperplane bound 14 over an algebraically
closed field. Neither normal case nor generic support is assumed. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty Q]

theorem rect_hyperplane14
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=2)
    (G : Finset I) (E : Submodule K (Matrix P S K)) (hE : supported T G E)
    (h5 : Module.finrank K E=5) : 14≤G.card := by
  classical
  have htotal : Module.finrank K (Matrix P S K)=6 := by
    rw [Module.finrank_matrix,Module.finrank_self,mul_one,hp,hs]
  have hlt : E<⊤ := lt_of_le_of_ne le_top (fun he => by rw [he,finrank_top,htotal] at h5; omega)
  obtain ⟨C,_,hC⟩ := exists_mem_notMem_of_lt hlt
  obtain ⟨f,hfC,hEf⟩ := Submodule.exists_le_ker_of_notMem hC
  have hf : f≠0 := by intro he; exact hfC (by simp [he])
  have hfd := nonzeroForm_ker_finrank f hf
  have he : E=f.ker := Submodule.eq_of_le_of_finrank_le hEf (by omega)
  have memE (M : Matrix P S K) (hm : f M=0) : M∈E :=
    he.symm ▸ LinearMap.mem_ker.mpr hm
  obtain ⟨t,ht⟩ := rowNormal_exists f hf
  have ht0 : t≠0 := by
    intro he
    apply ht
    apply LinearMap.ext
    intro a
    change f (Matrix.vecMulVec a t)=0
    simp [he]
  let R : Submodule K (S→K) := ⊤
  have hR : Module.finrank K R=2 := by rw [finrank_top,Module.finrank_fintype_fun_eq_card,hs]
  obtain ⟨s,_,hli,hspan⟩ := pair_basis_of_nonzero R hR t Submodule.mem_top ht0
  obtain ⟨x,y,hx1,hx2,hy1,hy2⟩ := dual_pair s t hli
  have hcol : Module.finrank K (colAggregate E)=3 := by
    have hh := Submodule.finrank_mono (show E≤columnBank (Q := S) (colAggregate E) from
      fun C hC => (test_le_doubleBank E hC).1)
    rw [columnBank_finrank,hs,h5] at hh
    have hm := Submodule.finrank_le (colAggregate E)
    rw [Module.finrank_fintype_fun_eq_card,hp] at hm
    omega
  have hrow : Module.finrank K (rowAggregate E)=2 := by
    have hh := Submodule.finrank_mono (test_le_rowOnlyBank E)
    rw [rowOnlyBank_finrank,hp,h5] at hh
    have hm := Submodule.finrank_le (rowAggregate E)
    rw [Module.finrank_fintype_fun_eq_card,hs] at hm
    omega
  by_cases hdep : ∃ c : K,rowNormal f s=c • rowNormal f t
  · obtain ⟨c,hc⟩ := hdep
    let r := s-c • t
    have hr0 : rowNormal f r=0 := by
      rw [show r=s-c • t from rfl,rowNormal_sub,rowNormal_smul,hc,sub_self]
    let H := (rowNormal f t).ker
    have hH : Module.finrank K H=2 := by
      have hh := nonzeroForm_ker_finrank (rowNormal f t) ht
      rw [Module.finrank_fintype_fun_eq_card,hp] at hh
      change Module.finrank K H+1=3 at hh
      omega
    have hHn : H≠⊥ := by intro he; rw [he,finrank_bot] at hH; omega
    obtain ⟨a1,ha1,ha10⟩ := (Submodule.ne_bot_iff _).mp hHn
    obtain ⟨a0,ha0,hind,_⟩ := pair_basis_of_nonzero H hH a1 ha1 ha10
    obtain ⟨ap,bp,h1,h2,h3,h4⟩ := dual_pair a0 a1 hind
    obtain ⟨k,hk⟩ := dotLin_surjective (rowNormal f t)
    obtain ⟨b,hb⟩ := nonzeroForm_surjective (rowNormal f t) ht 1
    let A : Fin 2→P→K := ![a0,a1]
    let Ap : Fin 2→P→K := ![ap,bp]
    let Rr : Fin 2→S→K := ![r,t]
    let X : Fin 2→S→K := ![x,y+c • x]
    have ha : ∀ i j,dotProduct (Ap i) (A j)=if i=j then 1 else 0 := by
      simp [Fin.forall_fin_two,A,Ap,h1,h2,h3,h4]
    have hxr : dotProduct r x=1 := by
      rw [dotProduct_comm]
      simp [r,dotProduct_sub,dotProduct_smul,hx1,hx2]
    have hxt : dotProduct t x=0 := by rw [dotProduct_comm]; exact hx2
    have hyr : dotProduct r (y+c • x)=0 := by
      rw [dotProduct_comm]
      simp [r,add_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_smul,
        hx1,hx2,hy1,hy2,smul_eq_mul]
    have hyt : dotProduct t (y+c • x)=1 := by
      rw [dotProduct_comm]
      simp [add_dotProduct,smul_dotProduct,hy2,hx2]
    have hr : ∀ i j,dotProduct (Rr j) (X i)=if i=j then 1 else 0 := by
      simp [Fin.forall_fin_two,Rr,X,hxr,hxt,hyr,hyt]
    have hAp : ∀ i,A i∈H := by simp [Fin.forall_fin_two,A,ha0,ha1]
    have hkA (i : Fin 2) : dotProduct k (A i)=0 :=
      (LinearMap.congr_fun hk (A i)).trans (LinearMap.mem_ker.mp (hAp i))
    have hkb : dotProduct k b=1 := (LinearMap.congr_fun hk b).trans hb
    have hG : ∀ p s i,i∉G→T.gamma (Matrix.vecMulVec (A p) (Rr s)) i=0 := by
      intro p j i hi
      apply hE _ _ i hi
      apply memE
      have hh : ∀ j,(rowNormal f (Rr j)) (A p)=0 := by
        simp [Fin.forall_fin_two,Rr,hr0,LinearMap.mem_ker.mp (hAp p)]
      exact hh j
    have hbG : ∀ i∉G,T.gamma (Matrix.vecMulVec b r) i=0 := by
      intro i hi
      apply hE _ (memE _ _) i hi
      exact LinearMap.congr_fun hr0 b
    exact rect_hyperplane14_rank1_normalized h hq G A Ap Rr X k b r x ha hr hkA hkb hxr hG hbG
  · have hNM : ∀ c : K,rowNormal f s≠c • rowNormal f t := by
      intro c he; exact hdep ⟨c,he⟩
    let G' := supportUnion T G E
    have hG' := supportUnion_supported G E hE
    have hG'n := supportUnion_form_nonzero T G E
    have hGc : G'.card≤G.card := Finset.card_le_card (supportUnion_subset T G E)
    obtain ⟨u,hu⟩ := generic_row_fiber G' E f hEf hG'n s t x y hspan hx1 hx2 hy1 hy2 ht hNM
    let p := s+u • t
    have hpn : rowNormal f p≠0 := by
      rw [show p=s+u • t from rfl,rowNormal_add,rowNormal_smul]
      intro he
      apply hNM (-u)
      apply LinearMap.ext
      intro a
      have hh := LinearMap.congr_fun he a
      change rowNormal f s a+u*rowNormal f t a=0 at hh
      change rowNormal f s a=(-u)*rowNormal f t a
      linear_combination hh
    let H := (rowNormal f p).ker
    have hH : Module.finrank K H=2 := by
      have hh := nonzeroForm_ker_finrank (rowNormal f p) hpn
      rw [Module.finrank_fintype_fun_eq_card,hp] at hh
      change Module.finrank K H+1=3 at hh
      omega
    let F (i : I) : H→ₗ[K] K :=
      (rowNormal ((LinearMap.proj i).comp T.gammaLin) p).domRestrict H
    have hF (i : I) (hi : i∈G') : F i≠0 := by
      obtain ⟨a,ha,hg⟩ := hu i hi
      intro he
      exact hg (LinearMap.congr_fun he ⟨a,LinearMap.mem_ker.mpr ha⟩)
    have hproper (i : I) (hi : i∈G') : (F i).ker≠⊤ := fun he => hF i hi (LinearMap.ker_eq_top.mp he)
    obtain ⟨a0,ha0⟩ := exists_avoid_finset G' (fun i => (F i).ker) hproper
    have hA (i : I) (hi : i∈G') : T.gamma (Matrix.vecMulVec a0.val p) i≠0 :=
      fun he => ha0 i hi (LinearMap.mem_ker.mpr he)
    have hGpos : 0<G'.card := by
      have hh := native_col_mass h G' E hG'
      rw [hq,hcol] at hh
      omega
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hGpos
    have ha00 : a0.val≠0 := by
      intro he
      apply hA i hi
      rw [he,Matrix.zero_vecMulVec]
      exact congrFun T.gammaLin.map_zero i
    obtain ⟨a1,ha1,hai,_⟩ := pair_basis_of_nonzero H hH a0.val a0.property ha00
    obtain ⟨bp,ap,h1,h2,h3,h4⟩ := dual_pair a1 a0.val hai
    obtain ⟨b,hb⟩ := nonzeroForm_surjective (rowNormal f p) hpn (-(rowNormal f t) a0.val)
    let y' := y-u • x
    have hpx : dotProduct p x=1 := by
      rw [dotProduct_comm]
      simp [p,dotProduct_add,dotProduct_smul,hx1,hx2]
    have hpY : dotProduct p y'=0 := by
      rw [dotProduct_comm]
      simp [p,y',dotProduct_add,dotProduct_smul,sub_dotProduct,smul_dotProduct,
        hx1,hx2,hy1,hy2,smul_eq_mul]
    have htx : dotProduct t x=0 := by rw [dotProduct_comm]; exact hx2
    have hty : dotProduct t y'=1 := by
      rw [dotProduct_comm]
      simp [y',sub_dotProduct,smul_dotProduct,hy2,hx2]
    have hC0 : Matrix.vecMulVec a0.val p∈E := memE _ (LinearMap.mem_ker.mp a0.property)
    have hC1 : Matrix.vecMulVec a1 p∈E := memE _ (LinearMap.mem_ker.mp ha1)
    have hC2 : Matrix.vecMulVec a0.val t+Matrix.vecMulVec b p∈E := by
      apply memE
      rw [map_add]
      change rowNormal f t a0.val+rowNormal f p b=0
      rw [hb,add_neg_cancel]
    exact le_trans (yang_rank14_normalized h hp hq hs G' E hG' hcol hrow
      a0.val a1 b bp p t x y' h2 h1 hpx hpY htx hty hC0 hC1 hC2 hA) hGc

#print axioms rect_hyperplane14
end M3Native
