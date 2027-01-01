import OddPlaneEightCount

/-! Exact integer alternative for a stationary projected four-code on
fourteen exterior labels with one extra relation. This is purely a
finite arithmetic lemma, independent of the field and the tape. -/
namespace M3Odd222
open scoped BigOperators
variable {L:Type*} [DecidableEq L]

theorem stationary_seven_count666 (F:Finset L) (n m:L→Nat) (z:Nat)
    (hz:z≤3) (hn:∀i∈F,1≤n i)
    (hm:∀i∈F,n i+2≤m i∧m i≤n i+3)
    (hone:∀i∈F,n i=1→m i+z≤5)
    (hsn:∑i∈F,n i=4) (hsm:(∑i∈F,m i)+z=14):
    (F.card=3∧∃i∈F,∃j∈F,i≠j∧n i=1∧n j=1∧m i+m j+z=9)∨
    (F.card=4∧∃i∈F,∃j∈F,i≠j∧n i=1∧n j=1∧m i+m j+z=8):=by
  classical
  have hc:F.card≤4:=by
    have hh:=Finset.sum_le_sum (s:=F) (fun i hi=>hn i hi)
    simpa [hsn] using hh
  have hl:3≤F.card:=by
    have hh:=Finset.sum_le_sum (s:=F) (fun i hi=>(hm i hi).2)
    rw [Finset.sum_add_distrib,hsn,Finset.sum_const] at hh
    change (∑i∈F,m i)≤4+F.card*3 at hh
    omega
  by_cases he:F.card=3
  · have hnot:∃k∈F,2≤n k:=by
      by_contra! h
      have hh:∀i∈F,n i=1:=fun i hi=>by have hpos:=hn i hi;have hlt:=h i hi;omega
      have hsum:∑i∈F,n i=∑i∈F,(1:Nat):=Finset.sum_congr rfl hh
      simp [hsn,he] at hsum
    obtain ⟨k,hk,hkn⟩:=hnot
    have hcard:(F.erase k).card=2:=by rw [Finset.card_erase_of_mem hk,he]
    obtain ⟨i,j,hij,hijset⟩:=Finset.card_eq_two.mp hcard
    have hi':i∈F.erase k:=by rw [hijset];simp
    have hj':j∈F.erase k:=by rw [hijset];simp
    have hi:=Finset.mem_of_mem_erase hi'
    have hj:=Finset.mem_of_mem_erase hj'
    have hnSum:=Finset.sum_erase_add F n hk
    have hmSum:=Finset.sum_erase_add F m hk
    rw [hijset,Finset.sum_insert (by simpa using hij),Finset.sum_singleton,hsn] at hnSum
    rw [hijset,Finset.sum_insert (by simpa using hij),Finset.sum_singleton] at hmSum
    have hni:=hn i hi
    have hnj:=hn j hj
    have hni1:n i=1:=by omega
    have hnj1:n j=1:=by omega
    have hnk2:n k=2:=by omega
    have hmi: m i≤4:=by have hh:=(hm i hi).2;omega
    have hmj: m j≤4:=by have hh:=(hm j hj).2;omega
    have hmk: m k≤5:=by have hh:=(hm k hk).2;omega
    have hzi:=hone i hi hni1
    have hzj:=hone j hj hnj1
    have hpair:m i+m j+z=9:=by omega
    exact Or.inl ⟨he,i,hi,j,hj,hij,hni1,hnj1,hpair⟩
  · have h4:F.card=4:=by omega
    have h1(i:L) (hi:i∈F):n i=1:=by
      have hsum:=Finset.sum_erase_add F n hi
      have hpos:=Finset.sum_le_sum (s:=F.erase i) (fun j hj=>hn j (Finset.mem_of_mem_erase hj))
      have hc':(F.erase i).card=3:=by rw [Finset.card_erase_of_mem hi,h4]
      rw [hsn] at hsum
      simp [hc'] at hpos
      have hh:=hn i hi
      omega
    let e:Fin 4≃{i // i∈F}:=(Fintype.equivFinOfCardEq (by simpa using h4)).symm
    let a:Fin 4→Nat:=fun i=>m (e i).val
    have hsum:(∑i:Fin 4,a i)+z=14:=by
      have heq:(∑i:Fin 4,a i)=∑i∈F,m i:=
        (Equiv.sum_comp e (fun j:{i // i∈F}=>m j.val)).trans
          (Finset.sum_subtype F (fun _=>Iff.rfl) m).symm
      rw [heq]
      exact hsm
    have hlo(i:Fin 4):3≤a i:=by have hh:=(hm (e i).val (e i).property).1;rw [h1 _ (e i).property] at hh;exact hh
    have hup(i:Fin 4):a i≤4:=by have hh:=(hm (e i).val (e i).property).2;rw [h1 _ (e i).property] at hh;exact hh
    have hzup(i:Fin 4):a i+z≤5:=hone _ (e i).property (h1 _ (e i).property)
    have hex:∃i j:Fin 4,i≠j∧a i+a j+z=8:=by
      by_contra! hn'
      have h01:=hn' 0 1 (by decide)
      have h02:=hn' 0 2 (by decide)
      have h03:=hn' 0 3 (by decide)
      have h12:=hn' 1 2 (by decide)
      have h13:=hn' 1 3 (by decide)
      have h23:=hn' 2 3 (by decide)
      have hl0:=hlo 0
      have hl1:=hlo 1
      have hl2:=hlo 2
      have hl3:=hlo 3
      have hu0:=hup 0
      have hu1:=hup 1
      have hu2:=hup 2
      have hu3:=hup 3
      have hz0:=hzup 0
      have hz1:=hzup 1
      have hz2:=hzup 2
      have hz3:=hzup 3
      rw [Fin.sum_univ_four] at hsum
      omega
    obtain ⟨i,j,hij,hijsum⟩:=hex
    exact Or.inr ⟨h4,(e i).val,(e i).property,(e j).val,(e j).property,
      fun he=>hij (e.injective (Subtype.ext he)),h1 _ (e i).property,h1 _ (e j).property,hijsum⟩

#print axioms stationary_seven_count666
end M3Odd222
