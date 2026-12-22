# F215 — Exact affine-cube family at CP rank 8, minimum packet length 28

For a binary CP-eight dual with a full rank-eight bank and another bank representing the affine cube AG(3,2) (all columns (1,v)), no obstruction packet shorter than 28 exists **for any third bank**. An explicit 28-product obstruction detects the instance with the other bank also rank eight. The family has exactly eight obstructing presentation types modulo affine-cube label automorphisms. This does not classify general CP rank-eight duals or narrow the unconditional packet interval [12,28].

Fix the full bank to basis e₁,…,e₈ and the affine-cube bank to evaluation rows (255,170,204,240). The third bank is represented by its relation code K⊂F₂^8 with no unit, and dimension ≤5 (marginal rank ≤2 is blind by F201). RREF coverage gives 244,484 relation spaces, 533 charts modulo the 1,344 affine automorphisms. A separate exact Burnside pass uses the graph of AGL(3,2) by cycle type and an oppositely pivoted code enumeration, reproducing all counts: charts by marginal dimensions 3 to 8 are 84, 232, 163, 45, 8, 1 respectively. Any tensor gauge equivalence beyond this quotient is immaterial; we only assert distinct presentation charts.

For this fixed bank the legal atom criterion is as in F212: y∧z=0, x∧z in the B relation code, x∧y in the C relation code. The mod-4 scalar's bit is computed by the exact row-sum half-bit identity of F213, which simplifies here since A=e-labels and y∧z=0. Over all charts 73,980 compatible atoms are tested for odd dependencies. Only these eight are positive, with K_C given by basis masks:
    () at rank 8;
    (7), (15), (31), (127), (255) at rank 7;
    (13,242), (85,174) at rank 6.
No charts are positive in lower C marginal ranks.

For the eight positive charts respectively (714,460,412,302,266,266,150,126 legal atoms), the support condition at most 27 is encoded by exact Gaussian-equivalent XORs and sequential cardinality. All eight DRAT proofs have been verified with drat-trim. They are compressed losslessly in the branch as `zero_packet_cp8_affine_chartJ_cap27.drat.gz`; decompress to temporary local file and replay with the corresponding CNF. Floating solver results are not used in the proof. A 28-atom witness for chart 0 is saved, replacing the older 35-atom affine-cube upper construction in F204. The other seven charts are positive by exact parity dependencies; no claim that all seven attain 28.

Reproduce with `zero_packet_cp8_affine_code_explore.py`, `zero_packet_cp8_affine_code_burnside.py`, `zero_packet_cp8_affine_code_sat.py`; exact archived inputs, models and DRAT logs are adjacent. Scope is a fixed family, not a proof against all higher-rank duals.
