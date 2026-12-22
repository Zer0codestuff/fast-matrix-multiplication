# C1237. Two tight masked leaves cannot give the two-bridge width-eight/25 tape

For full M_(2,2,n) with exact physical output groups C_j, let \(E_j(t)\subset A\otimes C_j\) be the actual B-slice image of the sum of all j-local products over the Laurent field, and \(E_j\) its Grassmannian limit. Let \(S_j\subset A\otimes C_j\) be the native full B-slice image of the block. The C-shared products may have arbitrary A and B factors and arbitrary poles.

**General assertion.** If all \(E_j\subset S_j\), and \(0<L:=\sum_j(\dim S_j-\dim E_j)\), the shared count is at least \(L+1\). In particular full width8/25 with exactly two shared products and the prescribed 4+4 split cannot be built using two *slice-saturated masked leaves*: if each local group's actual B-slice image has dimension seven, then the two shared products are insufficient. Any candidate two-bridge25 must instead have at least one local group whose slice image has dimension ≥8 even though its regular projected target has slice dimension seven. This is a constraint on the actual local tensor, not a lower saying width8/25 is impossible.

## 1. The native slice space contains no rank-one rays

A nonzero point of S_j corresponds to \(X\mapsto XB\) for a fixed nonzero 2×|I_j| scalar matrix B. Its rank as a matrix \(A\otimes C_j\) equals \(2\operatorname{rk}(B)\), which is at least two in every characteristic. Hence S_j, and in particular E_j when E_j⊂S_j, are disjoint from the projective Segre of rank-one short/output rays.

## 2. Quotient away local slice spaces, not their product supports

Project \(A\otimes C_j\) integrally by the saturated moving slice spaces E_j(t), giving a joint codomain \(D(t)=\bigoplus_j (A\otimes C_j)/E_j(t)\). This operation is linear over the DVR and kills each local tensor sum, even if its individual products have polar cancellation. The residual tensor \(R(t)\in B\otimes D(t)\) tends to the direct sum \(R_0\) of native slice maps modulo E_j. Its B-flattening column rank is L, with image \(R=\bigoplus_j S_j/E_j\). Since at most q shared products remain, q≥L.

Suppose q=L. The generic B-flattening image is then precisely the span of the q projected shared short/output vectors, and its Grassmannian limit is R, by the rank of the regular special tensor. Consider any one shared product \(a(t)\otimes b(t)\otimes c(t)\), choosing primitive normalized a,c. Some C_j component of c has nonzero reduction. In that block the reduced dyad \(a(0)\otimes c_j(0)\) is nonzero and not in E_j, so its projected vector is still primitive; its limit is part of the corresponding limit ray in R, regardless of the primitive scalar or B scaling. But belonging to \(S_j/E_j\) would give \(a(0)\otimes c_j(0)\in S_j\), impossible by §1. Contradiction. No smoothability or polarization assumption enters the proof; it uses only the rank-equal Grassmannian limit after a split quotient.

## 3. Application to the two-bridge 4+4 chart

For width8/25 with exactly two shared C products, C1233 proves their B-span limit has one line in each B_j, and the 11+12 counts. Quotient by that moving B span and project to local C_j; this yields a regular approximant to the retained-seven native block on each side. Its slice image lies in E_j(t); hence E_j contains the native retained-seven image. If the literal local tensor already has B-slice dimension seven, its limit is exactly that native retained-seven image. In particular E_j⊂S_j and codimension one. If both leaves are tight, L=2=q, contradiction to §§1–2. The same applies if “masked leaves” are precomposed by any Laurent linear B map (which cannot raise their actual B-flattening rank above seven), whether or not each product individually stays physically supported. One-sided masked **auxiliary directions in the actual local sum**, not just a changed native gauge, are therefore essential in this class.

Independent of C1234's pole lower; neither result excludes the broader two-bridge chart with a larger local slice image. No external publication.
