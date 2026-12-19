# Two faults over every associative ring: 390 clean, 481 worst

The integer 313-product algorithm for 7×7 by 7×9 multiplication now has an exact correction rule for any two wrong bilinear products, including products inside the checks, over **every associative ring**. It uses **390 products on a clean run and 481 in the worst case**. All 24 rank-one checks use subset sums: the two check vectors have only 0 and 1 as coefficients. Signed integer linear combinations, equality and control flow are assumed reliable. No ordinary-rank, speed or optimality claim attaches to 481.

The smaller 390/425 upper bound in characteristic two uses a separate adaptive witness. The point here is independence of the ring: the same listed operations work over integers, fields of any characteristic, composite residue rings and noncommuting blocks.

## Certificate

Raw main fault directions are the 283 primitive integer output matrices. For any k of them, 1≤k≤4, let W be the 63×k submatrix of raw rows, and H the 24×k matrix of measured contractions. The exact audit proves:

    row_lattice(H with any 4−k rows deleted) = row_lattice(W).

Checking exactly 4−k deletions covers any smaller number. The deletion coordinates are the possible differing auxiliary fault groups in a comparison of two fault patterns. The largest main census uses 261,630,670 quadruples. The complete audit covers 362,918,634 support/deletion cases, with zero violations. This tests the full integer subgroup, not just ranks over a set of fields.

Most cases have an explicit gcd-one witness among determinants on their surviving rows, certifying that the measured rows generate Z^k. For every other case, the verifier compares canonical integer row Hermite normal forms of the surviving measured and raw rows. Inner products on the shortcut use bounded small integers. The fallback integer updates are computed with checked wide intermediates. The input fixture is regenerated from the original SHA-pinned ternary formula and the 24 listed Boolean checks. A separate signed lift attains the same counts and has its own full lattice replay.

The first eleven checks independently have primitive columns and pair minor gcd one when their auxiliary unit columns are included. Thus a zero first-eleven syndrome already implies the exact output, even when two products can fail. The remaining thirteen checks are only evaluated after a mismatch.

## Decoder

For any two putative fault supports, the difference uses at most four augmented directions. On the surviving measurements that are not faulty check coordinates, the integer row-lattice equality determines their main output difference. Therefore two compatible explanations must give the same output correction even over a ring with additive torsion. For a concrete runtime, enumerate pairs of input or check fault directions; each pair has an explicit integer left inverse computed from Bézout combinations of its two-by-two minors. Recover the possible two additive errors, test against every measured syndrome, and subtract the first valid main-output correction. There is no division of ring elements.

The executable replay corrects two failures on noncommuting 2×2 blocks both over the integers and over Z/6. It includes pairs of failed checks in different groups, one failed original and one failed final reference, and two original failures. The tests reproduce both 390 and 481 products.

## Reproduce

    python3 -B verify_universal_two.py
    python3 -B verify_universal_two.py --signed-control
    python3 -B universal_two_online.py

Both exact audits compile standard C++17 and create only temporary local files. The [general theorem](UNIVERSAL-THEOREM.md) gives field-independent overhead of order f log(2+D/f) checks for any integer matrix product formula. Its construction is separate from this compact finite witness.
