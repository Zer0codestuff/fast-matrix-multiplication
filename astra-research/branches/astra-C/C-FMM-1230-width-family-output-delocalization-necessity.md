# C1230. Output delocalization in literal support layouts

C1229 extends to arbitrary local counts. Let r be the products of a Laurent formula for full M_(2,2,n), and let q be the number whose C factor is supported on two or more physical width columns over the Laurent field. A product whose C factor is entirely in one two-dimensional output width is local there; write l_j for its multiplicity. Project away the shared B factor span as in C1229, and let d_j=dim(G∩B_j). The jth native width has short flattening rank exactly 2(2−d_j) after projection, because the two independent physical output factors copy a 2−d_j dimensional input space. Therefore l_j≥4−2d_j. Independent B_j give Σd_j≤dimG≤q, so

    r = q + Σ l_j ≥ 4n−q.

Every literal support pattern for full width-eight border 25 needs at least seven products with cross-width C outputs; transposing gives at least seven with cross-width B inputs. At equality q=4n−r, the global span must split as ⊕(G∩B_j), each local group must be at its projected short flattening floor, and each shared product must contribute independently to the global span. In particular this rules out schemes with a common global full-output gate and arbitrarily many independent small local blocks, not just the specific weak Feig recipe.

This is a necessary statement about the **whole formal factor supports**, not just reduced heads (which may all collapse). It is invariant under invertible changes inside each physical width but not arbitrary width mixing. There is no global rank result; up to column input and output relabeling, it is intended as a fast scope test for prescribed constructions.
