# F209 — Exact exclusion of 10-product binary zero-packet obstructions

For a fixed binary rank-one tape summing to zero, its termwise first lift modulo 4 always exists when it has at most ten products, in any three marginal dimensions. Together with F203/F206 this locates the smallest nonliftable zero packet in [11,28]. Here counting factors permits repetitions. No statement about nonzero targets or unrestricted matrix-multiplication rank.

## Reduction to one tape family

Partition the binary zero tape into circuits as in F206; an obstruction in the full tape detects at least one of its circuits, and this survives projection into the intrinsic marginal spaces of that circuit. F208 leaves only the case N=10 and marginal dimensions (3,4,4). (Interchange tensor modes before the intrinsic test; this line concerns tensors, not noncommutative multiplication schedules.)

The projected tape of AB dyads is matroid-connected (unsplittable). If its span were a direct sum over some nontrivial partition of term positions, tensoring the associated projection with identity on C would turn the zero sum into two proper dependencies, contrary to being a circuit. Applying the Lovitz–Petrov splitting theorem to this two-factor family shows its column rank ≥3+4−1=6. On the other hand N−rank(C)=6 is an upper bound because every C row is in the kernel of the 12×10 AB dyad matrix. Thus AB has rank 6 and the C row space is **exactly** its 4-dimensional kernel. Similarly AC rank is 6 and BC rank is 7. These are necessary tests, not assumptions of the lifting search.

Any marginal change of basis or permutation preserves the zero-tape lift question: every invertible binary map has an invertible-mod-4 lift and any chosen term representatives differ by multiples of two. Intrinsic lifting implies ambient lifting via lifted inclusions; for the converse use a left inverse, so no change of the property.

## Coverage by a small physical list

* A is represented by 10 nonzero labels in F₂³. Sort by column position permutation; take the lexicographically least list under all 168 GL₃ relabelings. There are exactly 82 such profiles of full rank out of 7,560 sorted lists, checked also by an independent direct orbit removal.
* For B assign columns in this A order. Each column is a nonzero vector in the span of previously fixed B basis vectors or the next standard basis vector. Require nondecreasing binary numeric column labels inside each equal-A group. Coverage proof: fixing the previous span pointwise, a remaining column outside it can be made the next standard vector. At each position in a group, choose the least available existing-span column if any, since those labels are below the next standard vector's binary label; otherwise choose any next independent column and fix it. The previously unseen columns which become known at that moment all have the new high bit and are therefore no smaller than the new basis vector. Operations fix all previously assigned columns; groups can be permuted internally independently. Thus every candidate has at least one enumerated labeled chart, and no uniqueness is claimed for B.
* Pair-rank can increase by at least one at every increase of either marginal rank, since a new nonzero tensor using a fresh marginal is outside the old product space. Consequently r_AB−r_B and r_AB−r_A never decrease. Bounds 2 and 3, derived from final ranks 6/4/3, may be enforced on every prefix. The remaining recursion prunes only impossible final ranks. At a leaf with full ranks, construct C from the exact AB kernel; different kernel bases are equivalent. Exclude zero C column, wrong AC/BC ranks, and proper binary subtape dependency (circuit means rank 9). All survivors have literal binary sum zero.

## Exact verification

    A profiles                                 82
    prefix nodes                        4,910,338
    AB rank-6 full-B leaves             2,620,289
    C nonzero at every position           105,968
    + correct AC rank                       50,039
    + correct BC rank                       39,436
    final circuits                          39,184
    nonliftable                                  0

Each candidate computes the 48 coefficients of the integer tape modulo 4 and its binary half-carry. The 110 termwise derivative columns are over F₂. The half-carry lies in their span at **every** final circuit (bit-ripple carries and descending elimination in C++). An independent Python check reads the physical tapes, reconstructs all 48 literal integer counts and derivatives in a different coordinate order, uses ascending elimination, and verifies all 39,184 survivors; ranks 36…46, 51 surviving A classes. It rechecks the full initial A orbit count. It does not duplicate the B coverage solver.

Reproduce:
    clang++ -O3 -std=c++20 recursive-poison/zero_packet_ten_circuit.cpp -o recursive-poison/zero_packet_ten_circuit.run
    recursive-poison/zero_packet_ten_circuit.run dump >recursive-poison/zero_packet_ten_circuit_cases.log
    python3 recursive-poison/zero_packet_ten_circuit_check.py

Primary combinatorial input: [Lovitz–Petrov, Splitting Theorem 4](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/generalization-of-kruskals-theorem-on-tensor-decomposition/515357D904DD4AD1042F37BBCBC95B35) (two-factor case). No requirements on an ambient matrix-multiplication format.
