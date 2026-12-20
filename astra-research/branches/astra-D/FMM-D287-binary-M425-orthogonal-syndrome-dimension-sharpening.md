# The orthogonal cohort independently limits high-count profiles

Use D286. Let K_orth be the span of projected wrong syndromes of the y orthogonal products, and k=dim K_orth. Every such syndrome is trace zero, so trace on all of K has rank at most q−k. Moreover apply D286's same three-plane proof to K_orth alone: the identity part of the linear span of all allowable orthogonal lifts has dimension at most floor(k/2) because its trace-span vanishes. The projected orthogonal slots therefore span at most min(y,k+floor(k/2)) dimensions even including their non-identity part. These bounds are valid even if distinct orthogonal factors have physically collapsed to equal or zero projected vectors.

Consequently any binary rank-32 putative profile must obey both
  20−dim L ≤ w+q−k+floor(q/2),
  20−dim L+q ≤ z+w+min(y,k+floor(k/2)).
Together with 0≤k≤min(y,q), q≤12−D, x−D≤dim L≤D, x≤24, x≥56−2(z+2w), and x+y+z+w=32, these give a tiny exact integer census. Do not treat passing count profiles as feasible matrix decompositions.

The exact census gives these joint lower requirements on w:

| d | lower w |
|---|---:|
|16–18|8|
|19–21|7|
|22–24|6|
|25–27|5|
|28–30|4|
|31–33|3|
|34–64|d−32|

The first new all-count cuts beyond D286 include d=21 requiring w≥7, d=22–24 requiring w≥6, and d=25–27 requiring w≥5. Detailed dimension tuples and the independently replayable 4-deep finite loops are in the adjacent D287 compressed JSON and Python. No restriction on ordinary matrix units, physical symmetry, or preset factors is used.
