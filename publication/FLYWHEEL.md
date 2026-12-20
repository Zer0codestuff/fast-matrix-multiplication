# Fast Matrix Multiplication on Flywheel

Published on 19 December 2026 by zer0 under [Fast Matrix Multiplication](https://flywheel.paradigma.inc/node/001f6a36-01dd-473a-a2d9-410f48d4e534). These nine public contributions were verified locally. At the final listing none had an independent Flywheel check.

## Reading and reproducing the results

Download all attachments for a given node into one fresh directory. If the node uses ZIPs, extract every ZIP into that same directory, preserving relative paths. For the 55 rectangular schemes use all nine ZIPs, for odd LITA use all four and for the two masked compositions use all five. No private checkout is needed. The nodes contain the exact commands and comparison sources.

The attachment hashes below refer to the bytes from Flywheel, before extraction. Use `shasum -a 256 filename` on macOS to compare a download.

## Contributions

### [⟨7,7,9⟩ in 313 products over the integers with coefficients in {−1,0,1}](https://flywheel.paradigma.inc/node/47dc4be7-df1f-4e5d-a17a-7d7cb5da28b5)

An explicit ternary scheme lowers the 314-product all-ring baseline by one and matches the Wells rational count without denominators. Both the integer intermediate and the ternary result pass all 194,481 Brent equations.

Built on [parent 1](https://flywheel.paradigma.inc/node/104d35c5-6c98-48e8-a929-c10d39a1b133), [parent 2](https://flywheel.paradigma.inc/node/63b03ecd-7e67-4578-860a-384668db5240).

| Attachment | Bytes | SHA-256 |
| --- | ---: | --- |
| `integer313.json` | 114,761 | `b7067ab03bfc6943194b54e8a3a849035bea5f551d464f99e17a2370b558ea94` |
| `results.json` | 611 | `30490ac8324c9bd5d7b61de11c0fa1c22666c890ce1b0e4984f7ef5a3cd99c0b` |
| `ternary313.json` | 114,120 | `3d628b407fbbae4dc43d768b86972fe7025342fc3dbd6e45d110894dcaff4eef` |
| `verify313.py` | 1,896 | `ab74e23287fc68d2e933e67691a696185d4ab0090cfbdb6e907b66f7190bb027` |

### [⟨7,7,9⟩ with 313 products and 1,268 binary additions or subtractions](https://flywheel.paradigma.inc/node/cd33cb22-109d-4078-a820-3c67c1610001)

A change of basis within groups of terms reduces direct additions from 4,725 to 4,425. An explicit reusable circuit then uses 335 + 367 + 566 signed additions. All three maps and every output coefficient are checked.

Built on [parent 1](https://flywheel.paradigma.inc/node/47dc4be7-df1f-4e5d-a17a-7d7cb5da28b5).

| Attachment | Bytes | SHA-256 |
| --- | ---: | --- |
| `rebased313.json` | 113,939 | `847c19b79f614897c2933312f3723d14c8bf11f753c5eb41c777093dfa4624ef` |
| `results.json` | 405 | `4cbc287bb0f4706e07f78a6680501cc8a5519b8d9c1893fa074b7ec3e10b0144` |
| `schedule.json` | 15,722 | `26354780631c503cc4203cf88568f63de27da3fc2a1d7f63a77f87ecd8d6c96b` |
| `verify_circuit.py` | 2,496 | `e872ff9809b68a960206592509c4e18864b3254e553635f96e72cdc60d2254d5` |

### [55 rectangular rational schemes from LITA cuts, with replay recipes and four linear circuits](https://flywheel.paradigma.inc/node/f1345490-3226-45ff-b3e8-de27e73eddad)

All 55 beat a pinned dimension-32 reference table after closure. The largest saving is 122 products for ⟨25,30,30⟩. Direct verification covers 21,113,469,604 coefficients and 165 noncommuting block tests.

Built on [parent 1](https://flywheel.paradigma.inc/node/c1ee7c54-73b0-4b15-9951-9b68f5327642).

| Attachment | Bytes | SHA-256 |
| --- | ---: | --- |
| `rectangular-factors-01.zip` | 4,577,075 | `556bf844b39a2485e04093bf30b4e2c8e129561ab7c4772720756ca3db053574` |
| `rectangular-factors-02.zip` | 4,622,198 | `baa5d7cdc732c533de3e28ef217bcd4f6e7ab24a3cbcc3b043524922c3fd9dd7` |
| `rectangular-factors-03.zip` | 4,114,019 | `1e409dfa45e24c17bec2a67c343eeaf5b5b95ebbaa61bfdc7e1691bd787d46c7` |
| `rectangular-factors-04.zip` | 4,368,216 | `4a04329a5851afaa51c8adbfc311fe49b0eb04e5142d16c76a3ef4560e2e50a7` |
| `rectangular-factors-05.zip` | 3,848,276 | `c8c8e893cf0b5d6471a0191abf7bb9fd17736a38b1f3921511a00c6065174415` |
| `rectangular-factors-06.zip` | 4,455,647 | `c10c761a02f3e2260540ac1b19af2ed99da9e3672929dd452d710da8fb78effe` |
| `rectangular-factors-07.zip` | 4,526,683 | `67c8dae6030fec638b14aaf894a03d7f589f7ab6777251f9a7da4ddad1f2cd9e` |
| `rectangular-factors-08.zip` | 905,557 | `cf5b27f376cecc86576bc2f59e3a66479260710f7f2fa4175fcbe9a35f7915c4` |
| `rectangular.zip` | 1,289,851 | `abe49083088b97cd7ede96f50346120fe81c59b446cd945d4e468fee3337954d` |

### [Eight explicit rational restrictions of odd LITA, including ⟨46,46,47⟩ in 40,205 products](https://flywheel.paradigma.inc/node/5e95e4c3-15f5-403a-958d-7dfc5b968887)

Deleting a distinguished coordinate and solving for unused entries on the opposite leg produces rectangular schemes. All eight complete tensors pass exact checks, including 17,029,760,683 equations and 24 block trials.

Built on [parent 1](https://flywheel.paradigma.inc/node/c1ee7c54-73b0-4b15-9951-9b68f5327642).

| Attachment | Bytes | SHA-256 |
| --- | ---: | --- |
| `odd-schemes-factors-01.zip` | 3,803,584 | `f10b2a15db9a31b5678a6451a41b4cb31a7f6cb204e413e0f55c547c3eae501a` |
| `odd-schemes-factors-02.zip` | 3,745,893 | `a6eb8143ead0dd1375bd5c688c4bd1ab253b5877083a333341d06049dd02fb00` |
| `odd-schemes-factors-03.zip` | 4,341,683 | `7968980397bc5588dd21221f887bc9d92705c4f1e053c0425dfca8dd7c0dc420` |
| `odd-schemes.zip` | 4,616 | `4d4375fac8e2634dedde9f972db4a63eb2883c7608278d5f48f965e5a4b52f99` |

### [Four integral rectangular schemes by transferring terms between groups, including two at 1,152 products](https://flywheel.paradigma.inc/node/9667501c-3882-4f82-89f7-303cee15d1ea)

Exact integer factors for ⟨6,16,19⟩, ⟨8,12,19⟩, ⟨8,16,33⟩ and ⟨10,20,40⟩. The two 1,152-product schemes improve the indexed rational counts for their respective formats.

Built on [parent 1](https://flywheel.paradigma.inc/node/2f9e615f-4464-4727-85a2-400ddcedaddf).

| Attachment | Bytes | SHA-256 |
| --- | ---: | --- |
| `integer-schemes.zip` | 558,626 | `ece4468fbc64267b85c7f78f03de8cadc84dbb4bf1ed83503033cfaa743582fd` |

### [Grouped transfers for ⟨12,96,82⟩ over ℚ: 44,753 products versus a 44,981-product control](https://flywheel.paradigma.inc/node/cc6f1395-a9da-4e37-9e9d-1c95283281c2)

Three fully expandable schemes. Transferring rank-one pieces between groups saves 228 products over the supplied control. Complete coefficient checks and noncommuting tests pass for each expansion.

Built on [parent 1](https://flywheel.paradigma.inc/node/9667501c-3882-4f82-89f7-303cee15d1ea).

| Attachment | Bytes | SHA-256 |
| --- | ---: | --- |
| `grouped-12x96x82.zip` | 1,323,599 | `80eed52ebe0e5c066c8949fc80fda0f2bf3bb11ea3496367f996e8c125a3df22` |

### [Masked inner products in full rectangular schemes for ⟨46,84,57⟩ and ⟨46,86,57⟩](https://flywheel.paradigma.inc/node/f1ef667b-84af-425d-8f78-7f94133c85e3)

The two rational constructions use 96,247 and 97,114 products. The check tests every inner tensor and every distinct outer offset case. Four specialized inner algorithms are used only where their missing entries map to zero.

Built on [parent 1](https://flywheel.paradigma.inc/node/9667501c-3882-4f82-89f7-303cee15d1ea).

| Attachment | Bytes | SHA-256 |
| --- | ---: | --- |
| `grouped-bands.zip` | 9,626 | `9221bddccf96bf1bc397abe3f89f4d3100609d30533c9996e9cde67d02f69776` |
| `leaves-01.zip` | 4,873,802 | `ab9da8b1e90d41efb90351d4408ecd6db7e387502ae2cb686e7b3ceb25018d1f` |
| `leaves-02.zip` | 4,876,162 | `2889488ffe1a44b1a31a6286edfcb9503744ebcfa94194d89ce2b4a7ccf2b25c` |
| `leaves-03.zip` | 4,754,559 | `b549a379f2f76dc7282896ed9d937572758a36858eb9651c176738dea3266696` |
| `leaves-04.zip` | 538,778 | `908e0f4273f65dc7f9780c36106bafdeceb7306a8ed2961cfbb4a9f0a3d5b085` |

### [⟨4,4,4⟩ modulo 4: one extra product cannot lift any of five binary 47-term seeds](https://flywheel.paradigma.inc/node/b72a9d64-3f25-47ee-8756-ef34a2e448fc)

All 983,025 single-direction slice tests are inconsistent. This also excludes arbitrary single-term splits and a family of 65,488 nondegenerate binary 48-term decompositions per seed from lifting modulo 4.

Built on [parent 1](https://flywheel.paradigma.inc/node/f6b0b76d-e727-4aef-a8cd-90f4427c5247).

| Attachment | Bytes | SHA-256 |
| --- | ---: | --- |
| `single-slice-obstruction.zip` | 5,490 | `38358fdbf061123b7baf4c4f54255b3ac85ad9dcf7b253e731b8f4ddad073711` |

### [A sharp 486-product threshold for mod-4 lifts of a grouped ⟨9,9,9⟩ family](https://flywheel.paradigma.inc/node/722ff3ed-6564-4a25-bd51-607f8749a468)

For the fixed 63-term binary outer seed and arbitrary correct inner algorithms in its 34 groups, any lift modulo 4 needs at least 486 products. This includes the parent’s binary 482 construction. An integer 486 example attains the threshold.

Built on [parent 1](https://flywheel.paradigma.inc/node/ff5dbb3f-7e2a-420e-a560-30c9386d1ebb).

| Attachment | Bytes | SHA-256 |
| --- | ---: | --- |
| `grouped-lift.zip` | 18,884 | `050696a6718e23268ee0f7e4eaa33632610068cddd500c29799affcb0607fe3d` |

## Scope

The ternary scheme matches the Wells rational product count. Its gain is over the 314-product integer and ternary baseline. The 130 additional formats follow from composition in the stated reference model. The two lifting obstructions apply only to the families specified in their respective nodes. No universal square rank lower bound, change to the matrix multiplication exponent or runtime improvement is claimed.

All 30 original attachments (61,926,774 bytes) matched the locally prepared files and the service digests on readback.
