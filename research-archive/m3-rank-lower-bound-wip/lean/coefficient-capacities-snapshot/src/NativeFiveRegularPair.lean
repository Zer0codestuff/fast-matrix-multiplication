import NativeRegularTriple
import NativeCenterGauge
import NativeCoordinateCuts
/-! The regular coordinate-pair branch of the strict five-slice
native lower bound. Every three-coordinate extension contains at most
eleven labels, hence all relative tests centralize one nonscalar
semisimple operator; the entire native 2-by-2 block is then forced. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation
variable {K Q I:Type*} [Field K] [IsAlgClosed K] [Fintype Q] [Fintype I] [Nonempty Q]

theorem LiteralTestBasis.cut_mono {T:MatrixTape K (Fin 3) Q (Fin 3) I}
    {G:Finset I} {E:Submodule K (Matrix (Fin 3) (Fin 3) K)} {d:ℕ}
    (b:LiteralTestBasis T G E d) {J L:Finset (Fin d)} (h:J⊆L) : b.cut J≤b.cut L := by
  apply Submodule.map_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact Submodule.subset_span ⟨⟨j.val,h j.property⟩,rfl⟩

theorem LiteralTestBasis.cut_le {T:MatrixTape K (Fin 3) Q (Fin 3) I}
    {G:Finset I} {E:Submodule K (Matrix (Fin 3) (Fin 3) K)} {d:ℕ}
    (b:LiteralTestBasis T G E d) (J:Finset (Fin d)) : b.cut J≤E := by
  rintro _ ⟨x,hx,rfl⟩
  exact x.property

theorem LiteralTestBasis.test_mem_cut {T:MatrixTape K (Fin 3) Q (Fin 3) I}
    {G:Finset I} {E:Submodule K (Matrix (Fin 3) (Fin 3) K)} {d:ℕ}
    (b:LiteralTestBasis T G E d) (J:Finset (Fin d)) (j:Fin d) (hj:j∈J) :
    (b.test j).val∈b.cut J := ⟨b.test j,Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩,rfl⟩

theorem native_center_semisimple_nonScalar14
    {T:MatrixTape K (Fin 3) Q (Fin 3) I} (h:T.BrentExact) (hq:Fintype.card Q=3)
    (G:Finset I) (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hE:supported T G E)
    (h5:Module.finrank K E=5) (A D:Matrix (Fin 3) (Fin 3) K)
    (hAE:A∈E) (hA:A.det≠0) (hD:D∉K∙A)
    (hDsem:RelativeNoDefect (A⁻¹*D))
    (hComm:∀ C∈E,Commute (A⁻¹*D) (A⁻¹*C)) : 14≤G.card := by
  classical
  obtain ⟨b0,a0,ha0⟩:=eigenbasis_of_no_defect (A⁻¹*D).mulVecLin hDsem
  have hd : Module.finrank K (Fin 3→K)=3 := by simp
  let e:=finCongr hd
  let b:=b0.reindex e
  let a:=a0 ∘ e.symm
  have ha (i:Fin 3) : (A⁻¹*D).mulVecLin (b i)=a i • b i := by
    simpa [b,a] using ha0 (e.symm i)
  have hn : ¬∀ i:Fin 3,a i=a 0 := by
    intro he
    have hm : A⁻¹*D=a 0 • 1 := by
      apply Matrix.mulVecLin_injective
      apply (LinearMap.toMatrix b b).injective
      rw [eigenbasis_matrix_diagonal b _ a ha,matrix_mulVecLin_smul,Matrix.mulVecLin_one,
        map_smul,LinearMap.toMatrix_id]
      ext i j
      by_cases h : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,h,he j]
    have hD' : D=a 0 • A := by
      calc
        D=(A*A⁻¹)*D:=by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),Matrix.one_mul]
        _=A*(A⁻¹*D):=by rw [Matrix.mul_assoc]
        _=a 0 • A:=by rw [hm,Matrix.mul_smul,Matrix.mul_one]
    exact hD (Submodule.mem_span_singleton.mpr ⟨a 0,hD'.symm⟩)
  have hrep (b':Module.Basis (Fin 3) K (Fin 3→K)) (a':Fin 3→K)
      (ha':∀ i,(A⁻¹*D).mulVecLin (b' i)=a' i • b' i)
      (h01:a' 0=a' 1) (h12:a' 1≠a' 2) : 14≤G.card := by
    obtain ⟨T',E',hT',hE',h5',hc,hI⟩:=native_center_gauge h G E hE A D hA hAE hComm b' a' ha'
    exact native_center_01_support_fourteen hT' hq G E' hE' (h5'.trans h5) a' h01 h12 hc hI
  by_cases h01:a 0=a 1
  · have h12:a 1≠a 2 := by
      intro he
      apply hn
      intro i
      fin_cases i <;> simp [h01,he]
    exact hrep b a ha h01 h12
  · by_cases h02:a 0=a 2
    · let f : Fin 3≃Fin 3 := Equiv.swap 1 2
      let b':=b.reindex f
      let a':=a ∘ f.symm
      have ha' (i:Fin 3) : (A⁻¹*D).mulVecLin (b' i)=a' i • b' i := by
        simpa [b',a'] using ha (f.symm i)
      apply hrep b' a' ha'
      · simpa [a',f,Equiv.swap_apply_def] using h02
      · have he:a 2≠a 1:=fun h=>h01 (h02.trans h)
        simpa [a',f,Equiv.swap_apply_def] using he
    · by_cases h12:a 1=a 2
      · let f : Fin 3≃Fin 3 := Equiv.swap 0 2
        let b':=b.reindex f
        let a':=a ∘ f.symm
        have ha' (i:Fin 3) : (A⁻¹*D).mulVecLin (b' i)=a' i • b' i := by
          simpa [b',a'] using ha (f.symm i)
        apply hrep b' a' ha'
        · simpa [a',f,Equiv.swap_apply_def] using h12.symm
        · simpa [a',f,Equiv.swap_apply_def] using Ne.symm h01
      · have hinj : Function.Injective a := by
          intro i j he
          fin_cases i <;> fin_cases j <;> first | rfl | contradiction | exact False.elim (h01 he.symm) | exact False.elim (h02 he.symm) | exact False.elim (h12 he.symm)
        obtain ⟨T',E',hT',hE',h5',hc,hI⟩:=native_center_gauge h G E hE A D hA hAE hComm b a ha
        have hh := Submodule.finrank_mono hc
        have hcenter:=diagonalCenter_distinct a hinj
        omega

theorem native_five_regular_pair_impossible
    {T:MatrixTape K (Fin 3) Q (Fin 3) I} (h:T.BrentExact) (hq:Fintype.card Q=3)
    (G:Finset I) (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hE:supported T G E)
    (h5:Module.finrank K E=5) (h13:G.card≤13)
    (b:LiteralTestBasis T G E 5) (J:Finset (Fin 5)) (hJ:J.card=2)
    (A:Matrix (Fin 3) (Fin 3) K) (hAcut:A∈b.cut J) (hA:A.det≠0) : False := by
  classical
  have hdim:=b.cut_dim J
  rw [hJ] at hdim
  have hAsub : K∙A≤b.cut J:=(Submodule.span_singleton_le_iff_mem _ _).mpr hAcut
  have hA0 : A≠0 := by intro he; simp [he] at hA
  have hlt : K∙A < b.cut J := by
    apply lt_of_le_of_ne hAsub
    intro he
    have hh:=finrank_span_singleton (K:=K) hA0
    rw [he,hdim] at hh
    omega
  obtain ⟨D,hDcut,hD⟩:=exists_mem_notMem_of_lt hlt
  have hAreg : ∀ L:Finset (Fin 5),J⊆L→L.card≤3→
      (∀ C∈b.cut L,RelativeNoDefect (A⁻¹*C)) ∧
        (∀ C∈b.cut L,∀ D'∈b.cut L,Commute (A⁻¹*C) (A⁻¹*D')) := by
    intro L hJL hL
    have hh:=b.cut_card L
    have hcard : (b.cutSupport L).card≤11:=by omega
    exact native_regular_relative_commuting h (by simp) hq (b.cutSupport L) (b.cut L)
      (b.cut_supported L hE) hcard A (b.cut_mono hJL hAcut) hA
  have hDsem := (hAreg J (by rfl) (by omega)).1 D hDcut
  have hComm (k:Fin 5) : Commute (A⁻¹*D) (A⁻¹*(b.test k).val) := by
    let L:=insert k J
    have hJL:J⊆L:=Finset.subset_insert _ _
    have hlc : L.card≤3 := by change (insert k J).card≤3; have hh:=Finset.card_insert_le k J; omega
    exact (hAreg L hJL hlc).2 D (b.cut_mono hJL hDcut) (b.test k).val
      (b.test_mem_cut L k (Finset.mem_insert_self _ _))
  have hCommAll : ∀ C∈E,Commute (A⁻¹*D) (A⁻¹*C) := by
    intro C hC
    let F : Matrix (Fin 3) (Fin 3) K→ₗ[K]Matrix (Fin 3) (Fin 3) K := {
      toFun C':=(A⁻¹*D)*(A⁻¹*C')-(A⁻¹*C')*(A⁻¹*D)
      map_add' X Y:=by simp [Matrix.mul_add,Matrix.add_mul]; abel
      map_smul' c X:=by simp [Matrix.mul_smul,Matrix.smul_mul,smul_sub] }
    have hzero(k:Fin 5):F (b.test k).val=0:=sub_eq_zero.mpr (hComm k).eq
    have hrepr : C=∑ k,b.test.repr ⟨C,hC⟩ k • (b.test k).val := by
      have hh:=congrArg E.subtype (b.test.sum_repr ⟨C,hC⟩)
      simp only [map_sum,map_smul,Submodule.subtype_apply] at hh
      exact hh.symm
    have hFC : F C=0 := by
      rw [hrepr,map_sum]
      simp_rw [map_smul,hzero,smul_zero]
      simp
    exact sub_eq_zero.mp hFC
  have h14:=native_center_semisimple_nonScalar14 h hq G E hE h5 A D
    (b.cut_le J hAcut) hA hD hDsem hCommAll
  omega

#print axioms native_five_regular_pair_impossible
end M3Native
