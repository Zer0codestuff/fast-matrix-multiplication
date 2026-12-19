# Rewrite-Distance Obstruction (>= 9 Changed Products) and Coefficient-Growth Stability for Ternary <7,7,9>:313

Self-contained archive covering two exact audits of the ternary <7,7,9>:313 scheme (`47dc4be7`):
1. Rewrite-distance obstruction (`ultra-six-rewrite-distance/`): exhaustive classification over all 2,143,556,435,638,528 nonempty subsets of size <= 8 proving that every sum of <= 8 original products has tensor rank equal to its size over both F_2 and every characteristic-zero field. Consequently any 312-product <7,7,9> algorithm must replace at least 9 original products (and at least 9 product parities over Z).
2. Coefficient-growth stability and finite-memory obstruction (`ultra4-growth-313/`): proves every per-node positive diagonal scaling and coordinate relabeling of Wells 313 has growth base >= 7871.81653, whereas the explicit 63-state ternary 313 controller has certified growth base in [631.34157, 632.43251] (> 12.446x lower), within 0.21% of the exact unrestricted limit 39761/63, which no finite-memory controller can attain (`FINITE-MEMORY.md`).

## Verify from an empty directory
```sh
bash verify_all.sh
```
Note: `verify_all.sh` runs the fast certificate checks (all SHA256SUMS, `smallcheck.py`, and all `ultra4-growth-313` exact verifiers in ~10s). To rerun the full 22-stage exhaustive C++ rewrite-distance census across all 928M quartets (~3 minutes), run `cd ultra-six-rewrite-distance && python3 -B replay_bundle.py`.
