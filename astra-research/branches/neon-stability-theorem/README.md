# Sub-Rank Stability of Fast Matrix Multiplication via Walsh-Hadamard Sign-Switched Signed-Gram Operators

This directory contains the mathematical proof ([THEOREM.md](THEOREM.md)), exact rational certificates (`certs/*.json.gz`), certificate generators, and 100% standalone pure-Python-stdlib exact verifiers for our generalization of switched Signed-Gram roundoff stability across five flagship fast matrix multiplication (FMM) algorithms, using **zero added arithmetic operations**.

## Headline Certified Results (All Zero-Float Verified)

| Algorithm | Shape & Rank | Cubic Barrier | Classical Base | Universal Unsigned Switched Floor ($\overline{\beta}_{\ell_1}$) | Prior Best / Stationary SG | **New Certified Base (0 added ops)** | Exact Dual / $\ell_2$ Floor |
|---|---|---:|---:|---:|---:|---:|---:|
| **Strassen (1969)** | $\langle 2,2,2\rangle:7$ | 8 | 12 | 8 | 7.463644 (dual 7.437360) | **`< 6.550062`** ($p=5$, bin16 **`< 6.574650 < 7`**)<br>`< 6.616802` ($p=4$, bin16 `< 6.638588 < 7`)<br>`< 6.749697` ($p=3$, bin16 `< 6.767996 < 7`)<br>`< 7.172406` (pure 2-state transpose $k=4$) | Dual `> 6.477254` ($p=5$)<br>Dual `> 6.579989` ($p=4$)<br>Dual `> 6.721818` ($p=3$)<br>Dual `> 7.120633` (2-st)<br>$\overline{\beta}_{\ell_2} = 2+2\sqrt{2} \approx 4.828$ |
| **Winograd (1971)** (15-add SLP) | $\langle 2,2,2\rangle:7$ | 8 | 18 | 14 | 18 (rigid at all depths!) | **`< 12.940834`** (peel2; col `< 12.997227`) | $\overline{\beta}_{\ell_2} = 6.5$ |
| **Laderman (1976)** | $\langle 3,3,3\rangle:23$ | 27 | 35 | $73/3 \approx 24.3333$ | 35 (rigid at all depths!) | **`< 23.815503`** (peel2; col `< 23.959777`)<br>(1-lvl 3-state unsigned `25 < 27`) | $\overline{\beta}_{\ell_2} \approx 10.843$ |
| **AlphaEvolve / DPS (2025)** ($\mathbb{Q}$ dyadic) | $\langle 4,4,4\rangle:48$ | 64 | 288 | 256 | 288 (cl) / Strassen$^2$ SG 93.255 | **`< 87.006381`** (2-per Walsh, ALL 256 words!)<br>**`< 110.729290`** (1-lvl stationary, 0 switching!) | 1-lvl dual `> 104.109470`<br>$\overline{\beta}_{\ell_2} \approx 34.816$ |
| **Neon $\langle 7,7,7\rangle:248$** ($\mathbb{Z}_T$) | $\langle 7,7,7\rangle:248$ | 343 | 2125 | $7029/7 \approx 1004.1429$ | 2125 | **`< 998.356748`** (49-st peel3)<br>`< 1635.3190` (1-lvl stationary) | $\overline{\beta}_{\ell_2} \approx 141.607$ |
| **Ultra1 $\langle 7,7,7\rangle:246$** ($\mathbb{Q}$) | $\langle 7,7,7\rangle:246$ | 343 | 10415.5 | 2354.6352 | 10415.5 | `< 7222.4326` (1-lvl stationary) | $\overline{\beta}_{\ell_2} \approx 236.054$ |

## Exact Independent Replay (Pure Python 3 Stdlib Only)

No C++ compiler, LAPACK, NumPy, or third-party packages are needed for verification. From this directory:

```bash
python3 -B verify_all.py
python3 -B verify_execution_exact.py
```

- `verify_all.py` independently verifies all Brent equations (up to 117,649 equations for 7x7x7), global sign-consistency rigidity identities for Winograd and Laderman, Winograd's 15-addition DAG zero-cancellation, every finite-state symmetry reduction ($P_0$, Klein-4, $\mathbb{Z}_3$, $\mathbb{Z}_7^2$), every PSD inequality $D - H \succ 0$ via exact fraction-free integer Bareiss ($n \le 24$) or exact arbitrary-precision integer residual Gershgorin dominance ($n > 24$), every $K_U^2, K_V^2$ ratio, every exact rational transfer/peeling bound, every exact integer dual lower bound, and every exact rational IEEE binary16 higher-order effective base.
- `verify_execution_exact.py` executes the actual recursive finite-state controllers on concrete random integer matrices ($16 \times 16$, $8 \times 8$, $9 \times 9$) and confirms exact equality $C = AB$ with exact zero-added-operation multiplication and addition counts.

## Directory Layout

- `THEOREM.md`: Full mathematical proofs of Theorems 1-4 and exact rational summary tables.
- `verify_all.py`: 100% standalone pure-Python-stdlib exact verifier (zero floating-point trust).
- `verify_execution_exact.py`: End-to-end exact recursive matrix multiply and op-count verifier.
- `fmm_core.py`: Shared exact tensor, symmetry, PSD, and SDP discovery helpers.
- `build_certs_strassen.py`, `build_certs_flagships.py`, `build_certs_neon248.py`: Certificate generators (use `tools/sdp_diag` and `tools/sdp_balance` for numerical proposal only; verification is exact).
- `tools/sdp_diag.cpp`, `tools/sdp_balance.cpp`: Accelerate-LAPACK interior-point SDP proposal tools (discovery only, not trusted in verification).
- `certs/*.json.gz`: Exact rational primal certificates and exact integer dual witnesses.
- `explore/`: Exploratory search scripts from the discovery campaign.
- `SHA256SUMS`: Checksums for all core scripts, proofs, and certificates.
