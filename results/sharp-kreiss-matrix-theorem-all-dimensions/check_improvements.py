#!/usr/bin/env python3
"""Exact checks for IMPROVEMENTS.md. Standard library only: python3 -I -B check_improvements.py
These are finite-range tests of the inequalities; the proofs are in the text and in Lean."""
from fractions import Fraction as F
from math import comb, factorial

def need(c, m):
    if not c: raise SystemExit("FAILED: " + m)

def cstar(n): return F(1) if n == 1 else F(n**n, (n-1)**(n-1))
def L(n, m): return F(n**n * comb(n+m-2, m-1) * m**m, (n+m-1)**(n+m-1))
def K0(n): return F(4 * n**(n+1), (n+1)**(n+1))
E_LO = sum(F(1, factorial(i)) for i in range(25)); E_HI = E_LO + F(1, factorial(24))
PI_LO, PI_HI = F(314159265, 10**8), F(314159266, 10**8)

for n in range(2, 41):
    k0 = K0(n)
    need(L(n, 1) == 1 and L(n, 2) == k0, "L_1, L_2")
    need(1 < k0 < 4/E_HI and k0 < K0(n+1), "threshold range and monotonicity")
    prev = None
    for m in range(1, 50):
        need(L(n, m) <= k0**(m-1), "products of m kernels")
        r = L(n, m+1)/L(n, m)
        need(prev is None or r <= prev, "ratios decrease"); prev = r
    s = F(n-1, n+1)   # necessity: two equal kernels
    need(cstar(n) * n * s**(n-1) * (1-s)**2 == k0, "necessity value")

for n in range(2, 200):
    d = F(8, 3) * (F(1, 16*n) - F(1, 11*(2*n-1)))
    need(d == F(6*n-11, 66*n*(2*n-1)) and d > 0, "closed form of delta_n")
    for k in range(n, 2*n):
        need((2*k-1)*(2*k+1) <= 16*n*(n-1)*(k+1-n), "middle range")
    need(E_HI*(n - F(1, 2) - F(1, 16*n)) < cstar(n), "exponential constant below C*(n)")
    ell = F(n-1)/(PI_HI**2*(n-F(1, 2)) + PI_HI + 2)
    need(ell > F(1, 16*n), "sharper exponential loss")

# Section 0 of PROOF.md: e(n-1/2) - C*(n) < 1/(11(2n-1)) is false, < e/(11(2n-1)) is true
for n in range(2, 60):
    gap_lo, gap_hi = E_LO*(n-F(1, 2)) - cstar(n), E_HI*(n-F(1, 2)) - cstar(n)
    need(gap_lo > F(1, 11*(2*n-1)), "the sentence in section 0 is false as written")
    need(gap_hi < E_LO/(11*(2*n-1)), "corrected sentence")
print("n=2: e*3/2 - 4 =", float(E_LO*F(3, 2) - 4), " vs 1/33 =", 1/33, " vs e/33 =", float(E_LO/33))
print("K_0(n):", ", ".join("%d: %s=%.5f" % (n, K0(n), K0(n)) for n in range(2, 7)))
print("ALL CHECKS PASSED")
