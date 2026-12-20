# Opposite-chart null angular faces on arbitrary directed subgraphs

The wide opposite A/C chart fixes A=(a,b,-a,-b) and
C=(c,-c,d,-d) on selected arcs. A compatible two-level
B mask can additionally force B=(u,-u,-u,u). This
makes *each oriented face's* full 8-term angular packet
zero, not only the distinct-arc core.

## Minimal flag used in the proof

In mode B write raw ordinary upper/lower rows as p_i,q_i
and raw upper/lower covectors as alpha_j,beta_j. Signs
include the minus sign on the right half of the source
Coordinates view. The physical functional for P_B or Q_B
uses p_i+q_i with alpha_j or beta_j, and

    D_B(i,j)
      = (p_i-p_j) · B · (alpha_j-beta_j)
        - (p_j+q_j) · B · beta_j.

For a marked clique impose the ordinary B half mask
of size m×2m, plus (m−1)×m on an independent row
difference space and the nested column difference space.
The latter does not require any extra E35 logical input.
The A column space pairs surjectively with the entire
B row-sum-and-difference space; explicit exact dual
basis achieves the two disjoint row groups. The B column
space is the C row space's dual flag, with the difference
covectors first. All three lifts are checked over Q.

For an arbitrary directed graph E, simply mask the
literal supports of each of the above four functionals
for each i→j in E. The A/C masks are similarly the
supports of their two raw rank-one tests per arc. The
existing C coherent potential works independently for
each column: its raw column offset is the same for all
selected incoming rows at that column. The missing
synthetic tail for this ghost is determined by the
weighted closure. Therefore all three colour identities
hold on every selected arc with no assumption that
the reverse arc or any unmarked triangle is selected.

## Face cancellation, with no transfer or core

On a coherent selected oriented face, the two B cube
factors equal U=u_ij+u_jk+u_ki. The six B mixed
factors equal −U before the fixed global sign of the
barred pair. Factor out U; the remaining sum in the
A⊗C modes is the exact opposite-half face relation.
Equivalently, the four two-arc receiver terms and both
new repeats in the block-color proof now vanish:
the B factors are exactly P_B, Q_B, D_B, S_B. The
angle rewrite therefore has zero extra linear-tensor
leaves in both cases. In a whole clique, charging the
four still-active ordinary edge slots gives another
4m(m−1) stock deletions and removing both old repeats
gives 2m(m−1) further savings over the wide-A/C
analytic upper formula. The old local-face pivot reaches
the same null packet once these extra masks are assumed;
**do not report a gain versus that exact local control**.

## Exact controls

- Complete d8/m5, physical 16×17×17 with all three
  masks: rank 2058 from ordinary active source 2285, with
  160 original angular products gone and no replacements;
  local face control also 2058.
- Nonclique d8/m5 with a specifically asymmetric subset of
  15 directed arrows, eight oriented faces, 64 angular
  products all gone and no replacements. Three literal
  masks have 36,56,30 coordinate zeros respectively.
  Active ordinary source 2359, after angular and matched
  common-leg compression 2268, equal to local face
  control. Archived
  16x17x17_m2268_Q_B-E35-OPPOSITE-HALF-ZERO-CORE-NONLOCAL-m5-a1-B3-arc-b3d5d97ed-certificate.json.
- Both use the complete 21,381,376 exact Brent entries
  and three noncommuting block tests, no failures. The
  witnesses concern only their specified masked tensors.
