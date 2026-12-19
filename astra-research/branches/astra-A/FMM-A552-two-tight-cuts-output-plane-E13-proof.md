# A552: disjoint retained-factor cuts exclude a complete exceptional orbit

Work over F₂. Let T be ⟨3,2,3⟩ with output quotient by the three-dimensional space E whose row-major 9-bit basis is [13,32,66]. In the normal output basis induced by removing pivots 3,5,6, the output labels of the nine elementary row–column interactions are
`[[1,2,4],[5,8,0],[2,16,32]]`.
Each interaction uses the two identical inner coordinates. This is the orbit of 3,528 exceptional spaces in A541.

Choose two further *output* quotients, by spans ([5,34]) and ([4,32]) in the displayed six-dimensional output gauge. Both retain all 6 U dimensions, 4 output dimensions, and 4 W dimensions. The first cutoff leaves the W support with column vectors (W_1) and (W_0+W_2), each with 2 inner coordinates. The second leaves (W_0,W_1). In convenient retained W coordinates, both projected tensors have dimensions (6,4,4). The explicit labels and W projections are the small arrays in A552's independent C++ checker.

The two compact tensors have rank 8 exactly. In each, the B×W pair slice span has dimension 6. Any minimal rank (d) expression has independent pairs, so their span extends the known pair slice span by (d-6). Exhaust the actual rank-one atoms in the 4×4 rectangle (225), and either zero, one, or two extra independent cosets; only one 8-dimensional extension is spanned by atoms for each cut, with 15 atoms and 729 atomic bases. Independent C++ enumerates all masks passing the nonzero equal-row rank-one test and eliminates from the opposite pivot. The Python catalogue uses explicit outer products and produces the same 729 retained U-factor sets. All sets have eight distinct U factors. Among all 531,441 pairs, their minimum union size is **12**, with distribution 12:6561, 13:46656, 14:174960, 15:247860, 16:55404.

If the original quotient had at most 10 products, each cut drops exactly two W-support dimensions. Choose any two original W factors independent modulo that retained W support. Retract W onto it while killing those two factors; the projected tensor is unchanged, and the remaining at most eight products realize it. Thus each cut yields exactly eight surviving original U factors, with no change to U. The same original list of at most 10 U factors must contain both enumerated sets, but their union needs at least 12 factors. Contradiction. This is a joint condition on a single decomposition, not an addition of two independent rank bounds.

Reproduce in the branch:
```
clang++ -O3 -std=c++17 fmm_a552_two_tight_cut_independent_cover.cpp -o tmp/fmm_a552_independent
tmp/fmm_a552_independent
../../../.local/env/bin/python -B fmm_a551_rank_ten_tight_slice_lift_catalogue.py new-A551-E13.json 13 32 66
```
This excludes that full GL(3)×GL(3) and transpose orbit for the five-bridge rank29 case of A540. It does not exclude other bridge counts or solve general additivity.
