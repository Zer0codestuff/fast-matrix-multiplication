import HankelSymmetricGroupMoments
import AffineQuadMDS

/-! Symmetric aligned group banks give nine scalar moments.
The degree-eight coefficients are chosen explicitly from quartic
weights and the two quadratic Veronese factors. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

theorem aligned_group_nine_moments {n:Nat} (t:Fin n→F) (w:Fin n→F)
    (h:∀p:Fin 5,∑j:Fin n,(t j)^p.val • Matrix.vecMulVec (affineQuad (t j))
      (w j • affineQuad (t j))=0):
    ∀ k:Fin 9,∑j:Fin n,w j*(t j)^k.val=0 := by
  intro k
  let p:Fin 5:=⟨min k.val 4,by omega⟩
  let q:Fin 3:=⟨min (k.val-p.val) 2,by omega⟩
  let r:Fin 3:=⟨k.val-p.val-q.val,by dsimp [p,q];omega⟩
  have he:p.val+q.val+r.val=k.val:=by dsimp [p,q,r];omega
  have hh:=congrFun (congrFun (h p) q) r
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,Matrix.zero_apply,Pi.smul_apply,smul_eq_mul] at hh
  calc
    _ = ∑j:Fin n,(t j)^p.val*(affineQuad (t j) q*(w j*affineQuad (t j) r)):=by
      apply Finset.sum_congr rfl
      intro j hj
      change w j*(t j)^k.val=(t j)^p.val*((t j)^q.val*(w j*(t j)^r.val))
      rw [←he,pow_add,pow_add]
      ring
    _=0:=hh

theorem aligned_nine_or_fewer_zero {n:Nat} (t:Fin n→F) (ht:Function.Injective t)
    (hn:n≤9) (w:Fin n→F)
    (h:∀p:Fin 5,∑j:Fin n,(t j)^p.val • Matrix.vecMulVec (affineQuad (t j))
      (w j • affineQuad (t j))=0):∀j,w j=0 := by
  have hz:=aligned_group_nine_moments t w h
  intro j
  have hh:=vector_moments_zero t ht w (fun k:Fin n=>by
    simpa [smul_eq_mul,mul_comm] using hz (Fin.castLE hn k))
  exact hh j

theorem nine_moment_ten_nodes_kernel_dim (t:Fin 10→F) (ht:Function.Injective t):
    let A:Matrix (Fin 9) (Fin 10) F:=fun k j=>(t j)^k.val
    Module.finrank F A.mulVecLin.ker=1 := by
  intro A
  have hRows:LinearIndependent F A.row:=by
    let t':Fin 9→F:=fun j=>t (Fin.castLE (by decide:9≤10) j)
    let e:(Fin 10→F)→ₗ[F](Fin 9→F):={toFun:=fun v j=>v (Fin.castLE (by decide:9≤10) j),map_add':=by intros;rfl,map_smul':=by intros;rfl}
    have he:∀i:Fin 9,e (A.row i)=fun j=>t' j^i.val:=by intro i;funext j;rfl
    apply LinearIndependent.of_comp e
    change LinearIndependent F (fun i=>e (A.row i))
    simp_rw [he]
    exact powers_rows_independent t' (ht.comp (Fin.castLE_injective _))
  have hr:A.rank=9:=by rw [←Matrix.finrank_span_range_row,finrank_span_eq_card hRows,Fintype.card_fin]
  have hh:=A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,hr,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
  omega

theorem ten_node_nonzero_moment_word_fullsupport (t:Fin 10→F) (ht:Function.Injective t)
    (w:Fin 10→F) (hw:w≠0) (hm:∀k:Fin 9,∑j:Fin 10,(t j)^k.val*w j=0):∀i,w i≠0 := by
  intro i hi
  let S:=Finset.univ.erase i
  let e:Fin 9≃S:=Fintype.equivOfCardEq (by simp [S])
  let t':Fin 9→F:=fun j=>t (e j).val
  let w':Fin 9→F:=fun j=>w (e j).val
  have he:∀k:Fin 9,∑j:Fin 9,(t' j)^k.val • w' j=0:=by
    intro k
    simp only [smul_eq_mul]
    calc
      _ = ∑j:S,(t j.val)^k.val*w j.val:=Fintype.sum_equiv e _ _ (fun _=>rfl)
      _ = ∑j∈S,(t j)^k.val*w j:=(Finset.sum_subtype S (fun _=>Iff.rfl) (fun j:Fin 10=>(t j)^k.val*w j)).symm
      _ = ∑j:Fin 10,(t j)^k.val*w j:=by
        apply Finset.sum_subset (Finset.subset_univ S)
        intro j hj hjS
        have hji:j=i:=by simpa [S] using hjS
        simp [hji,hi]
      _=0:=hm k
  have hz:=vector_moments_zero t' (ht.comp (Subtype.val_injective.comp e.injective)) w' he
  apply hw
  funext j
  by_cases hj:j=i
  · simpa [hj] using hi
  · have hmj:j∈S:=by simp [S,hj]
    have hh:=hz (e.symm ⟨j,hmj⟩)
    simpa [w'] using hh

theorem ten_node_projected_vector_moments (t:Fin 10→F) (ht:Function.Injective t)
    (v:Fin 10→Fin 2→F) (hv:v≠0)
    (hm:∀k:Fin 9,∑j:Fin 10,(t j)^k.val • v j=0):
    ∃ (w:Fin 10→F)(z:Fin 2→F),z≠0∧(∀j,w j≠0)∧∀j,v j=w j • z := by
  let A:Matrix (Fin 9) (Fin 10) F:=fun k j=>(t j)^k.val
  let L:=A.mulVecLin.ker
  let u:Fin 2→Fin 10→F:=fun p j=>v j p
  have hu(p:Fin 2):u p∈L:=by
    apply LinearMap.mem_ker.mpr
    funext k
    have hh:=congrFun (hm k) p
    change ∑j:Fin 10,(t j)^k.val*v j p=0
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hh
  obtain ⟨p,hp⟩:∃p,u p≠0:=by
    by_contra hn
    push Not at hn
    apply hv
    funext j q
    exact congrFun (hn q) j
  let w:=u p
  have hL:Module.finrank F L=1:=nine_moment_ten_nodes_kernel_dim t ht
  have hline:F∙w=L:=by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (hu p))
    rw [finrank_span_singleton hp,hL]
  have he(q:Fin 2):∃c:F,c • w=u q:=by
    apply Submodule.mem_span_singleton.mp
    rw [hline]
    exact hu q
  choose z hz using he
  have hw:∀j,w j≠0:=ten_node_nonzero_moment_word_fullsupport t ht w hp (by
    intro k
    exact congrFun (LinearMap.mem_ker.mp (hu p)) k)
  refine ⟨w,z,?_,hw,?_⟩
  · intro hn
    apply hp
    rw [←hz p,hn,Pi.zero_apply,zero_smul]
  · intro j
    funext q
    have hh:=congrFun (hz q) j
    change v j q=w j*z q
    change z q*w j=v j q at hh
    rw [←hh,mul_comm]

set_option pp.fullNames true
#print axioms aligned_group_nine_moments
#print axioms aligned_nine_or_fewer_zero
#print axioms nine_moment_ten_nodes_kernel_dim
#print axioms ten_node_nonzero_moment_word_fullsupport
#print axioms ten_node_projected_vector_moments
end M3Integration
