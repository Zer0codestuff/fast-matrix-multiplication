# Release review

Conservative importance: **8.5/10, structural graph combinatorics**.

Full degree-free characterization of bounded mixed page number in
fixed vertex order by bounded thick-twist/thick-rainbow patterns:
O(t^3) separated and O(t^6 log(2t)) unrestricted. Direct HMP STACS25
latest 2412.12786v2 (Oct26)
https://arxiv.org/html/2412.12786v2 Lemmas 20–21 and Section 6
explicitly reduce the unbounded-degree problem to the separated
case and leave it open; the author current agenda explicitly
asks the same degree-free question. The prior matching bounds
are O(t^7) separated and O(t^10 log^2 t) general, with
degree dependence in the arbitrary graph extension. The
existing hierarchy and quotient ideas, Tardos's separated
2-interval transversal inequality (Theorem 1.2/Corollary 5.2),
Davies's circle-graph chromatic bound and elementary order
theorems are fully credited. Current direct and targeted
arXiv/GitHub/CertXiv/Hexagon searches found no equal-scope
unrestricted theorem.

Independent proof screen checked the strict disjoint-coordinate
Erdos–Szekeres argument for double-heavy rectangles, use of
the actual 2-interval transversal bound (including integer
line rounding), removal of star lines and diagonal palette
reuse. In the stack-only quotient transfer, the outerplanar
forest/parent-color grouping gives one-sided vertex-disjoint
stars; strict prefix/suffix witness and interstar noncrossing
enforce the nested thick pattern even with original endpoint
multiplicities. Greedy contiguous quotient hierarchy and
strict unused-left-block descent lift the nested witness
through all levels, with the O(t^6 log t) ledger. The reverse
thick pattern lower bound also holds in the original order.

Source manifest ecbcc5ee33a4c350b9f63da0976da529e86035dcc095f3adde008c0e2c485e5a
and all file hashes verified; independent default Python cold
BYTE_IDENTICAL, 2,885,909 exact controls. Prior v1/v2 sources
preserved. These are abstract structural existence bounds for
a prescribed vertex order, not actual routing, graph layout
software, packing, or hardware timing.
