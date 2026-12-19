# Fixed rank-48 DPS48: finite arbitrary rewiring with dyadic output gauges

Input exact signed programs have 55, 57, 57 live value gates when
the third map is evaluated in transposed orientation. Its final
transpose adds 48−16=32 gates, so a 200-total goal allows at most
168 evaluated noninput values. For each phase enumerate the original
coefficient vectors at offsets −1,0,+1 in powers of two, up to free
sign. The resulting exact rational palettes have 209/215/219 nodes
including inputs. An allowed value gate either adds/subtracts
two prior values or scales one proportional value. All alternate parent
sets are included (893/923/882 finite rules); exact reachability
does not permit cycles. A rank slot may use any present dyadic version
of its prescribed factor as long as all three output exponents for
that rank slot sum to zero. This permits alternate topologies and
product recentering; it is not merely the old fixed-DAG gauge test.

The broad pseudo-Boolean lazy reachability solver at budget 200
returned unknown after 75 seconds, and a finite-depth-order
version with at most two new nodes timed out as well. Those are not
negative certificates. In contrast, the following exhaustive
near-baseline checks did finish:

- synth_DPS48_dyadic_novel1_driver.py with C++ exhaustive companion:
  no circuit at cost ≤200 with at most one non-baseline value,
  despite exact dyadic output freedom and arbitrary rewiring.
  The replay records independent reachable exponent signatures per
  map, with one old value removed if using zero new values, or
  two old values removed if using one. A solution with more removals
  could restore unused old nodes to reach these exact counts; the
  enlarged allowed set cannot lose a reachable output.
- synth_DPS48_dyadic_novel2_driver.py: no solution with at most
  **two** non-baseline values. If placed in different maps, the
  prior per-map exact buckets show each can compensate at most
  one removed old node; the untouched map compensates none.
  If both are in one map, fix each choice of two new values in
  that map and compute every individually removable old value,
  with output exponent choices compatible with the other inputs.
  A valid deletion triple must consist only of individually
  removable values by monotonicity. Over 9,453 / 10,011 / 10,585
  exact same-map pairs, no pair makes even two deletions
  individually admissible simultaneously. Audited 519,915 /
  570,627 / 603,345 exact single-removal reachability cases.
  The retained proof is DPS48-JOINT-NOVEL2-EXHAUSTIVE.json.

The 201 baseline remains. This finite exclusion is not a bound for
more new values, wider scaling exponents, unlisted helper rays,
other separable basis choices, or other rank-48 decompositions.

## Extension to three new values

The exact same-leg triple enumeration checked 428,536, 467,180
and 508,080 candidates, respectively, and 79,159,300 single
baseline-removal reachability replays. No triple can replace
four baseline gates (best necessary one-removal histograms
reach only two, two, and zero removals). For split novelties,
replayed all 30,049 pairs on one leg without restricting
complementary exponents: no pair admits three removals, so a
pair plus a single cannot replace four; three isolated singles
cannot either. Thus 200 remains excluded for ≤3 novel values
in the finite ±1 exponent palette, not for unbounded circuits
or arbitrary gauges. `DPS48-JOINT-NOVEL3-EXHAUSTIVE.json` and
`synth_DPS48_dyadic_novel3_exhaustive.cpp` record/replay the result.
