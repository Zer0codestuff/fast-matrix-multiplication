# Research packages

Each directory preserves a separate checkpoint, including the data its
replay uses. Run `bash verify_all.sh` in the corresponding directory with
assertions enabled. The individual `RUN.md` files list dependencies and
the scope of the results. Some checkpoints share input files so they can
be verified separately.

| Topic | Entry point |
| --- | --- |
| Three- and four-slice tensor reconstruction | [Proofs and examples](overcomplete_tensor_reconstruction/RUN.md) |
| Stationary and switched Strassen bounds | [Signed Grams](strassen_signed_roundoff/RUN.md) |
| Rounded circuits and max-plus reductions | [Arithmetic lower bounds](fp_matmul_lower_bounds_apsp/RUN.md) |
| Componentwise accuracy | [Deterministic reduction](deterministic_componentwise_subcubic/RUN.md) |
| Coefficient leakage and precision | [Rounding obstructions](fp_leakage_and_mixed_precision/RUN.md) |
| Fault correction | [Schemes and limits](fault_tolerant_matmul/RUN.md) |
| Inner-index symmetries | [Field-specific bounds](inner_symmetry_lower_bounds/RUN.md) |
| Rectangular flattenings | [Rank barriers](linear_flattening_barriers/RUN.md) |
| Border restrictions | [Packing and catalysts](catalyst_border_packing/RUN.md) |
| Oblique composition and the 160-product scheme | [Nonslicing rigidity](oblique_nonslicing_rigidity/RUN.md) |
| Ternary 313-product algorithm | [Rewrite distances and growth](ternary313_rewrite_and_growth/RUN.md) |
| Three rational schemes | [Unequal-block composition](unequal_block_rational_records/RUN.md) |

The scripts check specific certificates, examples and reductions. They do
not by themselves verify every mathematical proof or establish priority.
In particular, the rewrite-distance script checks the saved manifest,
compilation and small cases. The full 22-stage search is a separate replay.
For the later Strassen controllers see the [six-level certificate](../astra-research/branches/neon-continuation/README.md).
