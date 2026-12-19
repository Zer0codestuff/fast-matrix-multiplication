# Oblique Subproduct Rigidity, Row-Decoded <3,8,9>:160, and Biaxial Characteristic Spectra

Self-contained archive (`ultra-two-nonslicing/`) covering:
- Sharp oblique subproduct rigidity on `<7,7,9>`: no independently billed proper subproduct composition below 320 (`verify_319.py`, `verify_recipes.py`).
- Explicit verified rational scheme `<3,8,9>:160` (`coded-evidence/8x3x9_m160_Q.txt.gz`, beating the pinned 162 baseline, checked both by `verify.cpp` and independent rational checker `independent_160.py`), plus sandwich-border bounds (`SANDWICH-BORDER.md`).
- Biaxial and orientation-dependent characteristic failure spectra (`biaxial/`): exact-vs-border gap approaching 2 (`double-floor/`), exact native-field pole penalty `(D-1)k + sum floor(D/q^j)` (`native-pole/`), characteristic selectors (`primecontexts/`), contextual border (`contextual/`), universal border (`universal-border/`), and orientation spectra (`orientation/`).

Large > 3 MB derived multi-axis factor dumps (`42x28x58_m30831_Q.txt.gz`, `72x26x39_m33700_Q.txt.gz`, etc.) are omitted to keep the archive compact; their exact hash/verification receipts and emitters are included.

## Verify from an empty directory
```sh
bash verify_all.sh
```
Requires Python 3.10+ (standard library only, offline) and a C++17 compiler with zlib (`-lz`) for `verify.cpp`.
