# A2139 — Exact critical-ray oracle for swapping the grouping axis during a soft flag map

Useful constructive continuation, not a 152 result. A2123 optimized the
sum of ranks of banks sharing the *unchanged A* factor. This note gives
an exact finite oracle for all three possible grouping modes after one
rank-one map update, including grouping on the *changing* factor.

Let B coefficient b_i change to b_i+z for precisely those terms i whose
six slack bits x_i have s·x_i=1; this is the exact width-eight flag update
ΔX=s⊗z for arbitrary 36-bit z. The remaining factors a_i,c_i are fixed.
The symmetric update of c_i is identical after permuting modes.

- If the output tape is regrouped by either fixed factor A or C, each
  group's paired matrix is updated by a rank-one correction. For each
  group, precompute its column and row spaces and the exact binary rank
  test (A2123): a drop is possible only for z in a finite affine
  half-space of the appropriate old marginal, and a penalty is
  rank-one outside. Thus all improving z are in the union of the
  actually enumerated drop half-spaces. If optimizing across all three
  grouping modes from a common baseline, an improving z in either fixed
  grouping necessarily has a drop in some group, since that grouping's
  own baseline is at least the global best baseline.
- If regrouping by the **changing** B factor, let M_t be its stationary
  bank at ray t and N_t the moving bank with old B factor t (both
  matrices in A⊗C; the ray t=0 is allowed in the augmented precursor).
  After the update, exact available count is

      f(z)=Σ_{t≠0} rank(M_t+N_{t+z}).

  Put S=Σ_{t≠0}rank(M_t)+Σ_t rank(N_t). For each t with N_t≠0, award
  rank(N_t) at z=t (the moving bank disappears); for every pair M_t,N_u
  with t≠0, at z=t+u award

      rank(M_t)+rank(N_u)−rank(M_t+N_u)≥0.

  These are **all** discounts from S, no double count: once z is fixed,
  each stationary bank is matched to at most one moving bank, whereas
  the disappearance only concerns the excluded ray 0. For every other
  z, f(z)=S. Therefore for each of the 63 nonzero s, enumerating occupied
  old ray pairs gives every z that can improve the changing-axis cost,
  without ever iterating 2^36 vectors. The implementation uses exact
  Gaussian elimination for each nontrivial discount, transparent cash
  bounds and reconstructs the projected products via matrix factors.

Caution: this is an exact optimizer of *one rank-one flag change and one
subsequent grouping*, not an optimizer of arbitrary simultaneously
changed maps, alternating pair-bank changes, or the full tensor rank.
