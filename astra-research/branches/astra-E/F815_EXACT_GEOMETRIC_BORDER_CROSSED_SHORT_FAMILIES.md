# F815. Explicit unbounded families at exact geometric border rank 3t+r+1 with crossed outputs

Private synthesis of the lower F813 (includes independently audited F812 for width four with a single cross; the many-collision and width-six transfers remain a separate audit) and the constructive parametric tape in fmm_F815_short_width_crossed_families_exact.py. This does not claim exact ordinary rank, or any result on full width eight. Matrix terms in the prototype are ordered without commuting input products.

## Family and sharp field scope

Take full width t multiplication M_t with short matrix x, add r new scalar input/output pairs (beta_j,s_j), and set

    T = M_t + sum_j beta_j [(u_j x_(h_j,1) + v_j x_(h_j,2)) s_j
                          + λ_j x_(h_j,2) c_(w_j,1)].

Each (u_j,v_j) is nonzero; λ_j arbitrary. The field and allowed pairs (w,h) are:

* t=4: every characteristic; (1,1),(3,1).
* t=5: every characteristic except 2; (1,1),(4,2).
* t=6: characteristic zero or p≥7; (3,2),(4,1),(5,1).
* t=7: characteristic zero or p≥7; (3,2),(4,1),(6,1),(7,2).

For these tensors the geometric border rank is exactly 3t+r+1. Attachments can repeat at any allowed width, in arbitrary number, with independent parameters. If all λ=0 these are older scalar companions; nonzero λ and u make the cross genuine in the displayed tensor, using an old output. No universality or isomorphism-class assertion about those parameters is required.

## Why upper and lower match

Admissibility F813 is immediate: set a=x_(h,1), b=x_(h,2), so for scalar head a_j=u_j a+v_j b, the cross wedge sends a_j to λ u_j b∧a into c_(w,1); the native old source section λ u_j b at input physical h and width w maps exactly to its negative (the other output is b∧b=0). This supplies the lower 3t+r+1.

For the upper, in each primary full-width Laurent tape use a term whose short-leg leading factor is a nonzero multiple of x_(h,2) and output-leg leading factor a nonzero multiple of c_(w,1). Rebalance Laurent powers into the old long input so these two legs are regular and have exactly the stated short and output leading directions. Add a suitable λ multiple of beta_j into this existing long input; the new term contribution is β_j λ x_(h,2) c_(w,1) at degree zero and has no polar part. Many modifications of this same long input superpose linearly. One added regular product per spectator supplies its displayed s_j term. No approximate product exceeds the old rank plus r.

The pinned source and slots are in the code: primary integral 13 for t4, 8+8 (Alekseev–Smirnov) for t5, 11+8 and 11+11 for t6/7 (Smirnov and Alekseev–Smirnov via F757/F783). For char7 the actual C994 repaired tangent tape is used on every required 11-leaf, not the nonintegral characteristic-zero tape. In particular F814’s single t4 cross is a literal integral rank14 Laurent tape with 148 ordered products of coefficient monomials, all 72 raw negative occurrences cancel, and all 18 target monomials correct, hence this case is not only existential.

F815 log records 60 exact replays: all width-site choices plus 11 mixed attachments at a time, characteristic zero and 2,3,5,7,11 where the stated source exists. This tests the directly proved symbolic construction; it does not infer a field-general claim from samples.

## Evidence and comparisons

F812 single-cross proof SHA a9572c10a32b…, independent analytic C1036 b99a8298…; F813 multi-cross proof 0a1cf90429ab… (independent audit of the new transfer not yet recorded here). F815 code ca78ffcf20db… and replay 61e46ff6c126… . C994 source reused as-is. The extension adds a genuine overlapping input/output construction, not a claim that the old primary ranks are new or that tensor border rank is generally additive. In the maximal case t7, the one-arm tensor has shape 4×15×15 and exact geometric border 23, distinct from full ⟨2,2,7⟩ in shape/content; increasing r gives shape 4×(2t+r)². No comparison to an ordinary dense product or Paradigma is implied.
