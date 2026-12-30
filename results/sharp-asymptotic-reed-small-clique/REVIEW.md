# Verification and scope

Conservative impact: 9/10, a universal sharp asymptotic regime of Reed's graph coloring problem, not the full conjecture or a measured speedup.

The theorem applies to all ordinary finite simple graphs, with no density assumption. Its two-level exchange and local conditional factorial bound yield a half-degree leading coefficient whenever the clique number is sublinear in maximum degree. This leading coefficient is sharp. Explicitly it does not assert an efficient algorithm, the list-coloring version, exact Reed, or measured hardware performance.

Independent checks: full proof read including physical disjoint-recipient exchanges, reverse transfers, forced-blank/cap conditioning, near-cap restoration, and moment tail. All original SHA-256 checks and a direct default-Python replay compared byte-for-byte with verified.json; author also reproduced via bash replay. Evidence includes 1,197 actual graphs, 3,587 palette pairs, 847,415 proper partial colorings, 65,133 maxima, 267,404 physical class transfers in each direction and 1,074,324 neighborhood transfers in each direction. Finite checks are not a substitute for the universal proof.

Current primary comparisons: Murff--Arsiwalla (arXiv:2612.39835, Dec 23 2026) give the global 3/4-degree plus 1/4-clique bound; Cheng--Wang (Dec 18 2026) supply related transfer methodology for strong edge coloring, credited in the proof. Peng--Wu (Dec 9 2026) author abstract explicitly describes a dense regime; the full text was not accessible, so no broader result is attributed to it. Earlier Bonamy et al. and fixed-forbidden-clique results are acknowledged. The current direct search did not identify an equal-scope unrestricted sublinear-clique theorem. The claim concerns exactly the regime stated, not a fully general exact or list version of Reed's conjecture.

The five source files are frozen and literal. This note and the release manifest are additive.
