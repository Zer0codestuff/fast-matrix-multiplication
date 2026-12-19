# An output-band hole in a two-defect E35 leaf admits a unimodular rank saving

Let n=2d+1 and let the strong two-defect E35 source have native
shape (2d,2d,n), with cost r_E35(d).
Cyclically rotate it to (n,2d,2d), so source leg B is the
output coefficient leg. We do not change the full tensor rank
claim. If one output row is not used in w of the 2d output
columns, the restricted leaf has

    rank ≤ r_E35(d) − 2 min(w,d) − [w≥d].

The absent band can be in any row and arbitrary selected columns,
not just a particular native coordinate block.

## Exact factor family

Choose real vertex h=0. Denote L=d−1 and D=d (synthetic vertex).
In source leg B the factor slots are:

- edge(i,0),slot8 and slot11 for every real i≠0, both involving
  A_C(i,0)=Y0(i,0)+Y2(i,0)=X0(i,0)+X2(i,0). Slot11 adds
  A_C(0,0) up to sign, since Y2(0,0)+Γ=A_C(0,0).
- vert(0),slot0 and slot5, proportional to A_C(0,0).
- boundary(0),slot26, proportional to A_C(D,0). This follows by
  expanding −seed_0−seed_1 = −(Y3−Y0)+(Y2+Y3)=Y0+Y2
  at (D,0) in the source heptad.

All 2(d−1)+2+1 slots survive the deletion list of the corresponding
two-defect source (edge i→0 is incoming, and the indicated vertex
and boundary slots are outside the earlier E35 omissions).
The right Q row used by all those forms is g=e_0+e_L+e_(2d)
in the long axis. For a real vertex i, summing the upper and
lower rows of P/t cancels the last d columns because the blocks
are (S,T) and (0,−T). The remaining covector ρ_i is the i-th S row,
in the first d real input directions. For i=D the remaining row
of P/t is proportional to e_L; its component e_(2d) vanishes
because the last adapted B row input was omitted by the defect.
Consequently the 2d+1 factors are separable ρ⊗g, with ρ span d;
for w<d the first w input directions contain the two vertex terms
and two edge terms for i=1,…,w−1. This gives 2w omissions for a
narrow band. With w≥d the entire family is removed.

More narrowly, within this one family a width-w subspace
can remove **at most 2w** when w<d. In the ρ_i basis the exceptional
vector e_L is Σ_i ρ_i. If a candidate subspace contains ρ0, each
ρ_i/ρ_i+ρ0 pair is either entirely in it or entirely outside,
so at most w−1 pairs fit alongside the two vertex terms. If
it also contains Σ_iρ_i with w<d, at most w−2 such pairs fit,
since its support outside the contained basis directions is
nonzero. If ρ0 is not in the subspace, at most one term from
each pair fits, and those terms are independent modulo span ρ0;
there can be at most w of them and at most one exceptional term.
This is a bound only on the indicated family, not on the full
projected tensor.

The basis change can be chosen unimodular: put g in the column
of L for the omitted output row, extend by standard basis
vectors (the needed g coordinate is 1), and permute the first
w or d output columns into the absent band. Then use
A_orig=L A_ext and output L^(-1) C_orig in that cyclic rotation.
This leaf tensor remains unchanged on retained outputs.
One can implement the row shear with 2·inner + 2·columns
linear operations before and after the leaf; column relocation
is free. Sparse primitive re-expansion is also exact.
Audited against archived E35 witness factor coefficients for
d=8,12,13,16,19,23,29, including every narrower width; see
B-E35-UNIFORM-BAND-FAMILY-AUDIT.json.

## Explicit ragged grouped application

The known ragged wrapper for 49×64×40, outer program
known/section5/3x4x5-r48-perminov_ZT-cd8003c.json, includes the
common-A group (0,47) with effective extents (16,16,8) and
(17,16,8). Its joined 17×16×16 leaf never needs output row 16
in its first eight columns. The basis change above concentrates
17 factors in that absent band and reduces exactly 2,385→2,368;
this exact punctured witness passes 18,939,904 masked Brent
coefficients and three independent noncommuting trials.

The full-rank grouped outer archive keeps the original matching,
all 17 other grouped leaves and 12 singleton terms at their
previous ranks (six 1,344 and six 1,230). Replacing just group
(0,47) gives 49×64×40/56,787, from the matched 56,804.
Archive 49x64x40_m56787_Q_B-E35-band-grouped-leaf.txt.gz;
uncompressed SHA256 62bf03cb7f054246e0364d43e636fbc18bee46b91e99f6343f5369603d679e57.
The exact outer sign tensor contains 56 nonzero positions among
3,136, proved while materializing. The leaf and group indices
are in its local certificate. Reproducer
materialize_E51_E35_bound_band_grouped_49x64x40.py.

B-E35-RAGGED-BAND-LIFT-CAP64.json reapplies the uniform rule to
existing prior F03/F06 grouping choices without rematching. The
comparator includes the best recorded plans from both of these
ledgers, both where the new pattern applies and where it does not,
and the latest final E51 rank updates. It is not a literature-global
comparison or a new full closure of regrouping possibilities.
Full-format 49×96×84 was explicitly excluded: both 12-column bands
in each wide group there use the larger row, so no band is missing.

All scripts and outputs are local. No publication or uploads.
