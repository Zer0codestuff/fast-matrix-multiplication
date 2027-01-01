import ProjectedRowDyads
import CriticalActiveMoments
import TwoDimBank
/-! Critical binary row pencil: if a rank-at-most-three dyad span
contains the two shift relations, at most three projective conductor
nodes can have a nonzero projected dyad. Uses only degree-two
Vandermonde elimination, all characteristics. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]
namespace CriticalSecondData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta:Fin 3→K}

def relationPencil (S:CriticalSecondData T eta) : Submodule K (RowPair3 K):=
  K∙(S.u1,-S.u0)⊔K∙(S.u2,-S.u1)

theorem relationPencil_coeff (S:CriticalSecondData T eta) {x:RowPair3 K}
    (hx:x∈S.relationPencil) :
    ∃ a b:K,x=a•(S.u1,-S.u0)+b•(S.u2,-S.u1):=by
  obtain ⟨v,hv,w,hw,rfl⟩:=Submodule.mem_sup.mp hx
  obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hv
  obtain ⟨b,rfl⟩:=Submodule.mem_span_singleton.mp hw
  exact ⟨a,b,rfl⟩

theorem relationPencil_dim (S:CriticalSecondData T eta) : Module.finrank K S.relationPencil=2 := by
  let a:RowPair3 K:=(S.u1,-S.u0)
  let b:RowPair3 K:=(S.u2,-S.u1)
  have ha:a≠0:=by
    intro he
    have hh:S.u1≠0:=S.uind.ne_zero (1:Fin 3)
    exact hh (congrArg Prod.fst he)
  have hb:b∉K∙a:=by
    intro he
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp he
    have hh:=congrArg Prod.fst hc
    obtain ⟨f,hf⟩:=linear_interpolate (Y:=K) S.uind (![0,0,1]:Fin 3→K)
    have h0:f S.u1=0:=hf 1
    have h1:f S.u2=1:=hf 2
    have he:=congrArg f hh
    change f (c•S.u1)=f S.u2 at he
    rw [map_smul,h0,h1,smul_zero] at he
    exact zero_ne_one he
  change Module.finrank K (K∙a⊔K∙b:Submodule K (RowPair3 K))=2
  rw [Submodule.finrank_sup_span_singleton hb,finrank_span_singleton ha]

theorem relationPencil_no_dyad (S:CriticalSecondData T eta) (x:RowPair3 K)
    (hx:x∈S.relationPencil) (t:K) (hshape:x.1+t•x.2=0) : x=0:=by
  obtain ⟨a,b,he⟩:=S.relationPencil_coeff hx
  rw [he] at hshape
  change (a•S.u1+b•S.u2)+t•(a•(-S.u0)+b•(-S.u1))=0 at hshape
  have hh (f:((Fin 3→K)→ₗ[K]K)): f (a•S.u1+b•S.u2)+t*(a*f (-S.u0)+b*f (-S.u1))=0:=by
    have hh:=congrArg f hshape
    simp only [map_add,map_smul,map_zero,smul_eq_mul] at hh
    simp only [map_add,map_smul,smul_eq_mul]
    exact hh
  obtain ⟨f,hf⟩:=linear_interpolate (Y:=K) S.uind (![0,0,1]:Fin 3→K)
  have hb:b=0:=by
    have hg:=hh f
    have h0:f S.u0=0:=hf 0
    have h1:f S.u1=0:=hf 1
    have h2:f S.u2=1:=hf 2
    simpa [map_add,map_smul,smul_eq_mul,h0,h1,h2] using hg
  obtain ⟨g,hg⟩:=linear_interpolate (Y:=K) S.uind (![0,1,0]:Fin 3→K)
  have ha:a=0:=by
    have hi:=hh g
    have h0:g S.u0=0:=hg 0
    have h1:g S.u1=1:=hg 1
    have h2:g S.u2=0:=hg 2
    simpa [map_add,map_smul,smul_eq_mul,h0,h1,h2,hb] using hi
  rw [he,ha,hb,zero_smul,zero_smul,zero_add]

theorem projected_pair_shape (S:CriticalSecondData T eta) (c:Fin 3→K) (i:I)
    (hi:¬secondInactive T eta i) :
    let d:=projectedRowPair T eta S.z0 S.z1 c i
    d.1+S.t i•d.2=0 := by
  change S.z0.val i•Matrix.vecMul c (T.W i)+S.t i•(S.z1.val i•Matrix.vecMul c (T.W i))=0
  rw [smul_smul,←add_smul]
  have hh:S.z0.val i+S.t i*S.z1.val i=0:=by
    unfold t
    rw [div_mul_cancel₀ _ (S.zfull i hi),add_neg_cancel]
  rw [hh,zero_smul]

noncomputable def projectedActive (S:CriticalSecondData T eta) (c:Fin 3→K):Finset I:=by
  classical
  exact S.active.filter (fun i=>Matrix.vecMul c (T.W i)≠0)

theorem projected_pair_nonzero (S:CriticalSecondData T eta) (c:Fin 3→K) (i:I)
    (hi:i∈S.projectedActive c) :
    (projectedRowPair T eta S.z0 S.z1 c i).2≠0:=by
  classical
  obtain ⟨ha,hc⟩:=Finset.mem_filter.mp hi
  exact smul_ne_zero (S.zfull i (Finset.mem_filter.mp ha).2) hc

theorem projected_nodes_three
    (S:CriticalSecondData T eta) (c:Fin 3→K)
    (hP:S.relationPencil≤pairBankSpan (projectedRowPair T eta S.z0 S.z1 c))
    (hD:Module.finrank K (pairBankSpan (projectedRowPair T eta S.z0 S.z1 c))≤3) :
    ( (S.projectedActive c).image S.t).card≤3 := by
  classical
  let G:=S.projectedActive c
  let d:=projectedRowPair T eta S.z0 S.z1 c
  let D:=pairBankSpan d
  change Module.finrank K D≤3 at hD
  change S.relationPencil≤D at hP
  by_cases hn:G=∅
  · change (G.image S.t).card≤3
    simp [hn]
  obtain ⟨i0,hi0⟩:=Finset.nonempty_iff_ne_empty.mpr hn
  let t0:=S.t i0
  let w:=d i0
  have hw2:w.2≠0:=S.projected_pair_nonzero c i0 hi0
  have hw:w≠0:=fun he=>hw2 (congrArg Prod.snd he)
  have hi0A:¬secondInactive T eta i0:=(Finset.mem_filter.mp (Finset.mem_filter.mp hi0).1).2
  have hwshape:w.1+t0•w.2=0:=S.projected_pair_shape c i0 hi0A
  have hwP:w∉S.relationPencil:=fun he=>hw (S.relationPencil_no_dyad w he t0 hwshape)
  have hwD:w∈D:=Submodule.subset_span ⟨i0,rfl⟩
  have heq:S.relationPencil⊔K∙w=D:=by
    apply Submodule.eq_of_le_of_finrank_le (sup_le hP ((Submodule.span_singleton_le_iff_mem _ _).mpr hwD))
    rw [Submodule.finrank_sup_span_singleton hwP,S.relationPencil_dim]
    exact hD
  obtain ⟨f0,hf0⟩:=linear_interpolate (Y:=K) S.uind (![1,0,0]:Fin 3→K)
  obtain ⟨f1,hf1⟩:=linear_interpolate (Y:=K) S.uind (![0,1,0]:Fin 3→K)
  obtain ⟨f2,hf2⟩:=linear_interpolate (Y:=K) S.uind (![0,0,1]:Fin 3→K)
  let f (t:K):(Fin 3→K)→ₗ[K]K:=f0+t•f1+t^2•f2
  have f0eval (t:K):f t S.u0=1:=by
    have h0:f0 S.u0=1:=hf0 0
    have h1:f1 S.u0=0:=hf1 0
    have h2:f2 S.u0=0:=hf2 0
    simp [f,h0,h1,h2]
  have f1eval (t:K):f t S.u1=t:=by
    have h0:f0 S.u1=0:=hf0 1
    have h1:f1 S.u1=1:=hf1 1
    have h2:f2 S.u1=0:=hf2 1
    simp [f,h0,h1,h2]
  have f2eval (t:K):f t S.u2=t^2:=by
    have h0:f0 S.u2=0:=hf0 2
    have h1:f1 S.u2=0:=hf1 2
    have h2:f2 S.u2=1:=hf2 2
    simp [f,h0,h1,h2]
  have hroot (i:I) (hi:i∈G) (ht:S.t i≠t0):f (S.t i) w.2=0:=by
    let x:=d i
    have hxa:¬secondInactive T eta i:=(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hxshape:x.1+S.t i•x.2=0:=S.projected_pair_shape c i hxa
    have hx0:x≠0:=fun he=>S.projected_pair_nonzero c i hi (congrArg Prod.snd he)
    have hx:x∈S.relationPencil⊔K∙w:=by rw [heq];exact Submodule.subset_span ⟨i,rfl⟩
    obtain ⟨p,hp,q,hq,hxeq⟩:=Submodule.mem_sup.mp hx
    obtain ⟨a,b,hp'⟩:=S.relationPencil_coeff hp
    obtain ⟨r,hq'⟩:=Submodule.mem_span_singleton.mp hq
    have hr:r≠0:=by
      intro he
      have hh:x∈S.relationPencil:=by rw [←hxeq,←hq',he,zero_smul,add_zero];exact hp
      exact hx0 (S.relationPencil_no_dyad x hh _ hxshape)
    have hx':x=(a•(S.u1,-S.u0)+b•(S.u2,-S.u1))+r•w:=by rw [←hp',hq'];exact hxeq.symm
    have h1:=congrArg (f (S.t i)) hxshape
    have hw1:=congrArg (f (S.t i)) hwshape
    rw [hx'] at h1
    change f (S.t i) ((a•S.u1+b•S.u2+r•w.1)+
      S.t i•(a•(-S.u0)+b•(-S.u1)+r•w.2))=f (S.t i) 0 at h1
    change f (S.t i) (w.1+t0•w.2)=f (S.t i) 0 at hw1
    simp only [map_add,map_smul,map_neg,map_zero,smul_eq_mul,f0eval,f1eval,f2eval] at h1 hw1
    have he:r*(S.t i-t0)*f (S.t i) w.2=0:=by
      linear_combination h1-r*hw1
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hr (sub_ne_zero.mpr ht))
  have hcount:((G.image S.t).erase t0).card≤2:=by
    by_contra! hbad
    obtain ⟨D0,hD0,hDc⟩:=Finset.exists_subset_card_eq (show 3≤((G.image S.t).erase t0).card from hbad)
    let e:Fin 3≃{t//t∈D0}:=Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hDc])
    let node:Fin 3→K:=fun j=>(e j).val
    have hnode:Function.Injective node:=fun j k he=>e.injective (Subtype.ext he)
    have hh (j:Fin 3):∑ k:Fin 3,(![f0 w.2,f1 w.2,f2 w.2]:Fin 3→K) k*(node j)^k.val=0:=by
      have hmem:node j∈(G.image S.t).erase t0:=hD0 (e j).property
      obtain ⟨ht,hmem⟩:=Finset.mem_erase.mp hmem
      obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hmem
      have h:=hroot i hi (by rwa [he])
      rw [he] at h
      simpa [f,Fin.sum_univ_three,pow_two,mul_comm] using h
    have hz:=Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hnode hh
    have hz0:f0 w.2=0:=congrFun hz 0
    have hz1:f1 w.2=0:=congrFun hz 1
    have hz2:f2 w.2=0:=congrFun hz 2
    obtain ⟨a,b,c,hvec⟩:=S.uspan w.2
    rw [hvec,map_add,map_add,map_smul,map_smul,map_smul] at hz0 hz1 hz2
    have ha:a=0:=by have h0:f0 S.u0=1:=hf0 0;have h1:f0 S.u1=0:=hf0 1;have h2:f0 S.u2=0:=hf0 2;simpa [h0,h1,h2] using hz0
    have hb:b=0:=by have h0:f1 S.u0=0:=hf1 0;have h1:f1 S.u1=1:=hf1 1;have h2:f1 S.u2=0:=hf1 2;simpa [h0,h1,h2] using hz1
    have hc:c=0:=by have h0:f2 S.u0=0:=hf2 0;have h1:f2 S.u1=0:=hf2 1;have h2:f2 S.u2=1:=hf2 2;simpa [h0,h1,h2] using hz2
    exact hw2 (by rw [hvec,ha,hb,hc];simp)
  have hmem:t0∈G.image S.t:=Finset.mem_image.mpr ⟨i0,hi0,rfl⟩
  have hh:=Finset.card_erase_add_one hmem
  change (G.image S.t).card≤3
  omega

#print axioms relationPencil_dim
#print axioms relationPencil_no_dyad
#print axioms projected_nodes_three
end CriticalSecondData
end M3Foundation
