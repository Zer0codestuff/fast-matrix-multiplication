# Exact finite width-three projected tape bound at excess four over F3

In the projected matching model, an exact width-three tape with
\(r=k+4\) products over \(\mathbb F_3\) has at most **10** output positions.
The Boolean-cubic construction with \(n=4\) attains 10. This is a finite
certificate, not an all-field bound at excess four, and says nothing
about full graph-mask tensor rank or a crossing bank.

## 1. Complete row catalog in a marked projective basis

Use the feature-lift reduction from the all-field excess-three proof.
Every feature is nonzero and distinct up to scaling, and the feature
matrix spans dimension 4. Thus a change of feature basis, and scaling
individual paired gate columns, permit the four marked axes
\(e_1,\ldots,e_4\) inside the feature set. All other features are chosen
among the 36 remaining projective points in \(PG(3,3)\), normalized
first nonzero entry 1. The first 4 entries of each scalar-routing row
can be set to zero by subtracting a feature-linear form. Then its
equal-position dyads at those marked axes are four basis lifts
\(R_1,\ldots,R_4\).

Rank-one-or-zero \(3\times3\) matrices project injectively modulo scalar
\(I\): a difference of two of them has rank at most two. The projection
table therefore has 339 entries including zero. For any proposed four
basis lifts and feature \(x\) the linear projection
\(\sum x_i\bar R_i\) either has no rank-one lift, or has exactly one.
In the latter case its first diagonal entry minus
\(\sum x_i(R_i)_{11}\) gives the scalar-routing coordinate \(\alpha(x)\).
This is precisely the row after subtracting the linear form to zero at
all four axes.

All quadruples of basis lifts are covered up to simultaneous similarity:
the first is zero, a nonzero nilpotent \(E_{12}\), or
\(\operatorname{diag}(\tau,0,0)\), \(\tau\in\{1,2\}\). For each, the
second is replaced by orbit representatives of the first's centralizer;
the third and fourth range over all 339 lifts. Centralizers are
\[
  \left[\begin{smallmatrix}a&b&c\\0&a&0\\0&h&i\end{smallmatrix}\right]
     \quad(a,i\ne0)
  \qquad\text{or}\qquad
  \operatorname{diag}(a,P)\quad(a\ne0,\ P\in GL_2(F_3)),
\]
for the nilpotent and semisimple cases. The zero first lift permits
the same normal forms for the second as for the first. Similarity
does not alter the scalar-routing coordinate when that coordinate is
defined via \(R(x)-\sum_i x_iR_i=\alpha(x) I\). There are
\((4+23+2\cdot24)\cdot339^2=8{,}619{,}075\) quadruples.

A projected row entry is recorded by its allowed mask \(M\) among the
36 features and the two masks of nonzero scalar coefficients 1 and 2.
Global nonzero scalar scaling of the row and duplicate row/mask pairs
are harmless for spans. Rows with fewer than 11 allowed points or
all-zero scalar coordinates cannot contribute towards an 11-dimensional
quotient. The resulting catalog has the following sizes.

| Allowed nonaxis features | Masks | Rows (up to scalar) |
| ---: | ---: | ---: |
| 12 | 872 | 1,608 |
| 13 | 6,576 | 6,576 |
| 15 | 7,064 | 7,064 |
| 21 | 2,528 | 2,528 |
| 27 | 180 | 180 |

The orbit reduction of these **masks** used in the certificate is only
the axes stabilizer: the signed coordinate-permutation group, with
generators swapping 1/2, cycling all four coordinates, and negating
coordinate 1. It puts the catalog into 174 root orbits and preserves
the requirement that the selected candidate features include the four
marked axes. The exploratory full-projective orbit file is not a
certificate: its transformations can move those four marked axes
outside a proposed feature set.

## 2. Exhaust intersection closure, not just individual masks

For any set \(Y\) of at least 11 candidate nonaxis features, exact
rank means the rank of the rows whose allowed masks **contain all
of \(Y\)**, restricted to \(Y\). If the rank is at least 11, there
is a subset of 11 coordinates on which those same rows have full
rank, and hence a candidate projected width-three tape for 11 outputs.
Conversely in any solution of size \(k\ge11\), choose the \(k\)
independent scalar-routing rows and intersect their masks. The resulting
set \(Y\) contains the original \(k\) features, and the exact rank
on \(Y\) is at least \(k\). Thus it is sufficient to check all mask
intersections of size at least 11. Start under one representative per
marked mask orbit; every intersection can be moved into a corresponding
representative this way without losing the four basis features.

At a node \(Y\) retain only rows with at least 11 allowed coordinates
there and at least one nonzero entry in that intersection. Every other
row is unusable, or zero, on any 11-subset below \(Y\). For any candidate
subnode, the same condition is hereditary. Therefore a simple upper
bound is the span of **all** retained rows extended by zero on their
undefined entries of \(Y\). A further pruning if the upper rank is
less than 11 is valid: restriction to a subset cannot increase rank,
and any supporting row agrees with the extension on that subset.
Otherwise recurse on every proper intersection with a retained row's
mask of size at least 11. Discarding a row which becomes zero cannot
lose a solution (take only a set of independent rows for the
intersection), and memoization is valid since any previous discard
remains unusable on the current subset regardless of the path.

The marked search examined **16,487,776** intersection nodes with no
rank 11; max exact rank seen 10. Independent dense modular elimination
confirmed the Boolean-cubic 10-mask uses 10 independent rows and
checked 450 distinct seeded controls, including 2,006 literal
11-subset ranks under small pruned nodes. These controls are additional
to, not a substitute for, the full marked search.

## 3. Replaying only the exact chain

1. Build and run private_width3_excess4_F3_projective_hyperplane_scout.cpp.
   Its deterministic JSON is
   PRIVATE-WIDTH3-EXCESS4-F3-PROJECTIVE-HYPERPLANE-SCOUT.json.
2. Write each mask (first column of 'allowed') to
   PRIVATE-WIDTH3-EXCESS4-F3-MASKS.txt and each scalar row as
   three space-separated numbers (mask, coefficients-1 mask,
   coefficients-2 mask) to PRIVATE-WIDTH3-EXCESS4-F3-EXACT-ROWS.txt.
   Compile and run private_width3_excess4_F3_marked_mask_orbits.cpp.
3. Put the first number of each marked orbit in
   PRIVATE-WIDTH3-EXCESS4-F3-EXACT-REPS.txt. Run compiled
   private_width3_excess4_F3_projective_intersections.cpp; the marked
   output is PRIVATE-WIDTH3-EXCESS4-F3-MARKED-EXACT-INTERSECTIONS.json.
4. Optionally run private_width3_excess4_F3_verify_positive_and_prunes.py.

The corresponding characteristic-three optimum is now fully resolved
through \(k=20\) by this result, the width-three lower for excess at most
three, the degree-three Boolean construction, and the Frobenius bound
\(k+d\le\binom{d+2}{3}\): excess 5 is optimal for \(11\le k\le20\).
