# Two faults in characteristic two: an optimal 16-query checker

The 313-product algorithm for 7×7 by 7×9 multiplication now has an exact correction rule for **two arbitrary failed bilinear products over every associative ring of characteristic two**. It uses **390 products without faults and at most 425**. This includes failures in the checking products. The largest path makes 16 scalar rank-one output contractions, each costing seven separately recomputed products. Sixteen is optimal in the separate scalar-syndrome model, even with adaptive choices. The lower bound does not cover joint recomputation, reuse of main products, direct repeats, or other feedback. No ordinary-rank or speed claim is made.

Linear operations and comparisons are trusted. A physical multiplication may return any replacement. For characteristic two, the additive group is a vector space over F₂. The implementation uses only addition, the multiplication callback and equality. It need not know which ring supplies them.

## The exact binary decision tree

The 313 output directions collapse to 283 distinct nonzero 63-bit masks modulo two. A scalar output correction comes from no fault, one main fault or two main faults. Its minimum required number is c, so at most 2−c independently faulty checksum answers are allowed. There are exactly 1, 283 and 38,271 distinct masks with minimum counts 0, 1 and 2. A rank-one checksum has binary masks a and b on the output row and column coordinates. Its syndrome is the parity of the correction restricted to their rectangle, toggled if its separately evaluated reference is wrong. Two actual failures in one checksum may cancel; the allowed transcript set accounts for this.

The certificate fixes the first ten rank-one queries and trees for every possible ten-bit prefix. Subsequent queries may depend on previous responses. The independent replayer follows all 43,219 padded binary transcripts with the allowed lies and returns the exact mask in every case. The all-zero path uses 11 queries, and some allowed paths use all 16. The recipe is deterministic and does not rely on a probabilistic decoder.

For a 15-query depth bound, pad shorter runs with arbitrary dummy checks. Each correction with budget 2−c has a disjoint set of at least Σ C(15,j) transcripts for 0≤j≤2−c. Two lie schedules for the same correction lead to different transcripts at the first differing lie, even when later queries are adaptive. Across all corrections these sets total 42,920 transcripts, but only 32,768 binary transcripts exist. Thus 15 queries cannot suffice. In the separate checker model a nonzero scalar output probe with output coefficient matrix of rank r requires at least 7r independent bilinear products. This gives the 425-product worst-case lower bound in that model, including probes not restricted to rank one.

## Lifting the tree to arbitrary characteristic-two blocks

Every observed syndrome lies in the span of at most two fault values. The ten-query prefix signatures of all main directions have weight at least two, and each signature occurs at most twice. The weight-one auxiliary signatures are unique and disjoint from them. The 21 collided main signatures split on the first adaptive query in their own branch. The known eleventh fixed probe, used on the zero branch, also splits every collision. These facts are checked from the actual certificate.

**Two independent values in the prefix.** Both faults have happened. Execute the missing eleventh probe, now error-free. Main and auxiliary signatures are distinct after it. The two coefficient columns of the observed syndrome generate a two-dimensional binary space. It has just three nonzero signatures; any possible explanation chooses two. At most three output corrections remain. Distinct possibilities differ on an output coordinate, so at most two truthful entry probes settle it.

**At most one independent value in the prefix.** If the observations remain in the span of one nonzero value E, follow the certified binary path by interpreting 0 and E as bits. To see why this is valid even if error values are hidden, project the additive span of the actual faults by each binary linear functional taking E to one. Each projection has the same observed path and at most two projected faults. The unique binary output implies that the block correction in each entry is either zero or E as decoded. If all observations stay zero, the same reasoning works for every linear functional.

An observation outside ⟨E⟩ needs a separate branch. With zero ten-query prefix, two independent faults could not already be hidden; both nonzero late observations must then be reference faults, so the main output is correct. With a nonzero singleton signature, an outside observation means one fault happened before and one in the current query, so the one possible early direction gives the answer. Hidden independent prefix faults can occur only in a collided main pair. Its first adaptive query separates the two directions. When that first response is outside ⟨E⟩, both faults are now spent. Repeating that query distinguishes a failed response from two previously hidden independent errors and recovers their two magnitudes. When the separating response was within ⟨E⟩ but a later response is outside, the first separating response had to be truthful and identifies the single early direction. These exceptions never exceed the scalar worst-case depth.

The correction can thus run the 16-query scalar tree unchanged unless it detects independent block values. A two-dimensional initial prefix finishes in at most 13 checks. A later out-of-span observation either finishes immediately or needs the one early repeat just described. The noncommuting replay injects distinct 2×2 binary matrix values into: two colliding main terms, two noncolliding terms, an adaptive check after a main fault, and two checks with an uncorrupted main answer. It also reproduces the exact 425-product worst path.

The signed eleven-probe witness in universal11.json gives a related detection guarantee over every associative ring, without assuming characteristic two. The exact gcd of the two-by-two minors of any two signature columns is one. An integer combination of their adjugate formulas gives an integer left inverse on those two directions, so an all-zero syndrome cannot conceal a nonzero output correction caused by up to two faults. That separate statement does not extend the 425-product recovery bound outside characteristic two.

## Reproduce

    python3 -B binary_two_verify.py
    python3 -B binary_two_online.py

