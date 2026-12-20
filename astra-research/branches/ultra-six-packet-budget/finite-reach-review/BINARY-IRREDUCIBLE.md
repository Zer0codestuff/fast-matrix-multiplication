# Binary starts can also be immediately irreducible

BINARY-REACHABILITY may require the input to have no repeated product and no immediate one- or two-product shortening, under its labelled-list state model. First code the active binary starting list with the pair-protecting version of the binary (or Boolean tag) stencil in a padded active core, so no two initial active factors share a ray in any mode. Then hide each coordinate reserve pair as two equal rank-four B,C blocks added in characteristic two. Its common first factor is the target A unit. Use the intended B,C units as the first coordinates and three private dummy coordinates in each of B,C. In bit-mask notation (least significant bit for the target coordinate), the two lists' four B columns and inverse C rows are:

```
(15,2,7,4); (8,3,9,5)
(9,6,5,8);  (7,2,6,15).
```

In each pair, the B columns and inverse C rows give the identity coefficient matrix. The eight B rays are distinct; so are the eight C rays. None is the undisturbed first coordinate, so these rays never collide across independently allocated dummy-coordinate blocks or with the active starting tape. The ballast quotient construction gives no new collision with any core ray or within its own tape. No two initial products therefore have two proportional factors; applying a two-product exact shortening immediately is impossible. Decode both banks by elementary Gaussian shears within their shared-first-factor blocks, then merge the redundant dummy pairs, leaving the intended coordinate pair. All coefficients are binary. The number of private coordinates and the reserve banks stay polynomial, in the same order of choosing the active core, then reserves, then the outside ballast capacity. Intermediate repeated terms are allowed in the list model, as they must be for these reserve merges. No claim concerns a graph that forbids repeated terms at all intermediate states.

`python3 -B small_reserve_paths.py | cmp - small-reserve-paths-replay.json` verifies the explicit local decode and paid split; it also checks a signed small-integer companion. `python3 -B binary_ballast_extension.py | cmp - binary-ballast-extension-replay.json` checks the extension-field stencil exactly, including all quotient triples in a two-group toy and a direct expansion of its full binary tensor.
