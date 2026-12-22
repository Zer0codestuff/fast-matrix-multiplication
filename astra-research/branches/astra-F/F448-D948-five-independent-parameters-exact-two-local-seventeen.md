# Independent rank seventeen over Z₂ with two separately moving non-diagonal D948 slopes

For the full native D948/D956 projector geometry, take five independent parameters over Z₂:
```
t_a = 2 u_a,   x_a = 1+t_a,   y_a = 1+r_a t_a,
(r_0,r_1,r_2) = (1+2 v_0, 1+2 v_1, 1),
(u0,u1,u2,v1,v0) arbitrary in Z₂^5.
```
Subtract the 32 designated native exterior terms of this specialization from 4×4 cyclic matrix multiplication. The resulting residual tensor has exact ordinary rank 17 over Z₂ and over every Z/2^k. This is a true five-dimensional chart and includes two independently non-diagonal vertices. It neither proves the sixth parameter can vary independently nor implies an integer 17-tape at every integral parameter point. The marked whole matrix product remains rank at most 49 by this route.

After reconstruction of all first and second mode arrays and seven third mode arrays, recover the remaining ten third-mode factors from ten fixed native first-two-coordinate slices. The pivot list in the payload is [(11,0), (1,1), (5,7), (1,13), (1,7), (9,2), (15,1), (3,3), (12,5), (3,15)]; these form a unit binary matrix at the seed, and exact rational elimination yields the candidate over the five-variable field. Independently check all 4,096 full native polynomial identities against the pinned source with a common denominator of total degree 30. This step does not use correctness of modular extrapolation on unseen points. Primitive integer rational denominators of every coordinate of both core and exteriors are odd at all 32 parity classes, and the complete 4,096-bit residual at each class is identical to F424/F428's literal D961 source, i.e. 131,072 exact native comparison checks (plus corresponding exterior totals). Thus the displayed upper holds across the entire valuation-ring family and the mod-two lower applies at each point, not just at calibration parameters.

Exact verifier: `OPENBLAS_NUM_THREADS=1 ../../../.local/env/bin/python -B f441-replay/verify_F448_multi_symbolic.py 5`, pin 8818e41e722b27193fd021b58db06487f77e19c4b76e324a8302903ea8618e7b. Output `f441-replay/verify_F448_multi_symbolic_d5.json`, pin f17e8542ae89fbbcf471790f7426be21b518784cd89d55e59b90e4b98b2512be. Input rational calibrations used only for discovery of some legs: the five-dimensional simplex through degree 8 (1,287 points, including inherited diagonal slices); modular finite differences followed by exact Newton reconstruction. No external publication, full-torus assertion or global dense product-count improvement.
