import HighWeak
namespace M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
def HighWeak224_3_keys:List Nat := [283559, 414631, 811943, 943015, 291751, 299943, 431015, 828327, 959399, 308135, 312231, 443303, 447399, 451495, 550311, 615847, 681383, 746919, 30119, 95655, 38311, 103847, 169383, 566695, 632231, 697767, 763303, 46503, 112039, 50599, 116135, 181671, 247207, 185767, 189863, 255399, 292519, 358055, 300711, 366247, 431783, 497319, 829095, 894631, 960167, 308903, 374439, 312999, 378535, 444071, 509607, 448167, 513703, 452263, 30631, 38823, 169895, 567207, 698279, 47015, 51111, 182183, 186279, 190375, 567719, 633255, 698791, 764327, 47527, 113063, 51623, 117159, 182695, 248231, 186791, 190887, 256423, 309927, 375463, 314023, 379559, 445095, 510631, 449191, 514727, 453287, 48039, 52135, 183207, 187303, 191399, 187559, 253095, 191655, 257191, 257447]
theorem HighWeak224_3_keys_eq : (highWeakAtA (Counts.mk 2 2 4) [3, 13]).map (Graph.key (Counts.mk 2 2 4))=HighWeak224_3_keys := by decide
#print axioms HighWeak224_3_keys_eq
def HighWeak224_3_E : List (Nat × Nat) := [(0,0xffffffffffffffffffffffff),(1,0xffffffffffffffffffffffff),(2,0xffffffffffffffffffffffff),(3,0x0),(4,0x0),(5,0xffffffffffffffffffffffff),(6,0x0),(7,0xffffffffffffffffffffffff),(8,0x87c01fffffc0000fffffffff),(9,0x7ffe000fffffff000003fff),(10,0xf8000000ffffffffffffc000),(11,0xffffffff0000000000000000),(12,0x1a58643049d863f2187c1273),(13,0xe460783f8e607c3c1f8fe39c),(14,0xffbf9fc0f07f803fe00ffc1f),(15,0xffffffffffbfffcffff03fe0),(16,0xd01552aa00154aa9552a8000),(17,0xff3e1f0ce53e130f8643394a),(18,0x3fe000003ffff000003fff),(19,0xf06001c000783c18c)]
theorem HighWeak224_3_Eeq : edgeMemo (Counts.mk 2 2 4) HighWeak224_3_keys=HighWeak224_3_E := by decide
def HighWeak224_3_L : List (Slot × Nat) := [(((0,0,0),0),0x800012aa00000009552a8000),(((0,0,1),0),0x15400000154aa000000000),(((0,0,2),0),0x0),(((0,0,3),0),0x0),(((0,1,0),0),0x1a1804004118030200401042),(((0,1,1),0),0xe420180c8420100c06032108),(((0,1,2),0),0x0),(((0,1,3),0),0x0),(((1,0,0),0),0x3fff),(((1,0,1),0),0x0),(((1,0,2),0),0x3ffff000000000),(((1,0,3),0),0x3fe0000000000000000000),(((1,1,0),0),0x0),(((1,1,1),0),0x0),(((1,1,2),0),0x3c00c),(((1,1,3),0),0xf06001c0007800180),(((0,0,5),0),0x500000000000000000000000),(((0,1,5),0),0x10603002006000180000800),(((1,0,5),0),0x0),(((1,1,5),0),0x0),(((5,0,0),0),0x7c00d55ffc00006aad54000),(((5,0,1),0),0x7eaa000ffeab55000003fff),(((5,0,2),0),0xf8000000ffc0000fffffc000),(((5,0,3),0),0xffc01fff0000000000000000),(((5,1,0),0),0x40603008c060f0183c0231),(((5,1,1),0),0x4060330a406c30198cc294),(((5,1,2),0),0xffbf9fc0f07f803fe00c3c13),(((5,1,3),0),0xfffffff0f9bfe3cff8703e60),(((0,5,0),0),0x65e7e955bee7fcf4aa956fbd),(((1,5,0),0),0xffffffffffffffffffffc000),(((0,5,1),0),0x1bcaa7f37bcaa553f9fcdef7),(((1,5,1),0),0x0),(((0,5,2),0),0x0),(((1,5,2),0),0xffffffffffc0000ffffc3ff3),(((0,5,3),0),0x0),(((1,5,3),0),0xffc01ff0f9ffe3fff87ffe7f),(((0,5,5),1),0xaef9fcffdff9fffe7ffff7ff),(((0,5,5),2),0x0),(((0,5,5),3),0x0),(((1,5,5),1),0x0),(((1,5,5),2),0x0),(((1,5,5),3),0x0),(((5,0,5),1),0x283fffff003fffffffffffff),(((5,0,5),2),0x0),(((5,0,5),3),0x0),(((5,1,5),1),0x8180cf17819fc067f3c5ef),(((5,1,5),2),0x0),(((5,1,5),3),0x0),(((5,5,0),1),0xf83f928a003f9f094502bdce),(((5,5,0),2),0x0),(((5,5,0),3),0x0),(((5,5,1),1),0xffbfdffff5bfdbeffffffd6b),(((5,5,1),2),0xf8151fcc0015028fe6730000),(((5,5,1),3),0x0),(((5,5,2),1),0x7ffffff0fbffff01ff3ffff),(((5,5,2),2),0x40603f00007fc0000003ec),(((5,5,2),3),0x0),(((5,5,3),1),0x3fe00fffffffffffffffff),(((5,5,3),2),0x6401c30078fc19f),(((5,5,3),3),0x0)]
theorem HighWeak224_3_Leq : liveMemo (Counts.mk 2 2 4) HighWeak224_3_keys HighWeak224_3_E=HighWeak224_3_L := by decide
theorem HighWeak224_3_word0: candidateAtomWord (Counts.mk 2 2 4) HighWeak224_3_keys (Atom.plane 2 0 1)=0x9a18040040181c020000118c := by
  rw [candidateAtomWordMemo_exact (Counts.mk 2 2 4) HighWeak224_3_keys HighWeak224_3_E HighWeak224_3_L HighWeak224_3_Eeq HighWeak224_3_Leq]
  decide
theorem HighWeak224_3_word1: candidateAtomWord (Counts.mk 2 2 4) HighWeak224_3_keys (Atom.plane 1 0 0)=0xd0c0a0511ac0a450289446b5 := by
  rw [candidateAtomWordMemo_exact (Counts.mk 2 2 4) HighWeak224_3_keys HighWeak224_3_E HighWeak224_3_L HighWeak224_3_Eeq HighWeak224_3_Leq]
  decide
theorem HighWeak224_3_word2: candidateAtomWord (Counts.mk 2 2 4) HighWeak224_3_keys (Atom.plane 2 0 0)=0xd73e5f2ee53e5baf976bbb5a := by
  rw [candidateAtomWordMemo_exact (Counts.mk 2 2 4) HighWeak224_3_keys HighWeak224_3_E HighWeak224_3_L HighWeak224_3_Eeq HighWeak224_3_Leq]
  decide
theorem HighWeak224_3_word3: candidateAtomWord (Counts.mk 2 2 4) HighWeak224_3_keys (Atom.plane 0 2 1)=0xe7fff83ffffffffc1f8fffff := by
  rw [candidateAtomWordMemo_exact (Counts.mk 2 2 4) HighWeak224_3_keys HighWeak224_3_E HighWeak224_3_L HighWeak224_3_Eeq HighWeak224_3_Leq]
  decide
theorem HighWeak224_3_word4: candidateAtomWord (Counts.mk 2 2 4) HighWeak224_3_keys (Atom.plane 2 1 1)=0x1b1e070f671e1f0387c3d9ce := by
  rw [candidateAtomWordMemo_exact (Counts.mk 2 2 4) HighWeak224_3_keys HighWeak224_3_E HighWeak224_3_L HighWeak224_3_Eeq HighWeak224_3_Leq]
  decide
def HighWeak224_3_W:List (CandidateAtomWitness (Counts.mk 2 2 4) HighWeak224_3_keys .high) := [⟨(Atom.plane 2 0 1),0x9a18040040181c020000118c,by decide,HighWeak224_3_word0⟩,⟨(Atom.plane 1 0 0),0xd0c0a0511ac0a450289446b5,by decide,HighWeak224_3_word1⟩,⟨(Atom.plane 2 0 0),0xd73e5f2ee53e5baf976bbb5a,by decide,HighWeak224_3_word2⟩,⟨(Atom.plane 0 2 1),0xe7fff83ffffffffc1f8fffff,by decide,HighWeak224_3_word3⟩,⟨(Atom.plane 2 1 1),0x1b1e070f671e1f0387c3d9ce,by decide,HighWeak224_3_word4⟩]
theorem HighWeak224_3_mask:andMasks HighWeak224_3_keys.length (HighWeak224_3_W.map CandidateAtomWitness.value)=0 := by decide
theorem HighWeak224_3_cover (g:Graph) (hg:g∈highAtAPruned (Counts.mk 2 2 4) [3, 13]) : acceptKey (Counts.mk 2 2 4) (g.key (Counts.mk 2 2 4))=false :=
  high_weak_atoms_cover (Counts.mk 2 2 4) [3, 13] HighWeak224_3_keys HighWeak224_3_keys_eq HighWeak224_3_W HighWeak224_3_mask g hg
#print axioms HighWeak224_3_cover
end M3Graph
