# Three Verified Rational Rank Records by Unequal-Block Composition: <13,20,28>:4192, <8,29,29>:3891, <22,32,32>:11828

Self-contained archive containing three explicit rational non-commutative bilinear matrix-multiplication algorithms in `FMMQ1` format together with the standalone exact C++17 verifier `verify.cpp`:
- `<13, 20, 28>` in **4,192** products (beats pinned stronger closure 4,270 / Lille 4,271 by 78; 52,998,400 exact equations, 0 violations, 3 noncommuting block trials).
- `<8, 29, 29>` in **3,891** products (beats pinned stronger closure 3,945 / Lille 3,952 by 54; 45,265,984 exact equations, 0 violations, 3 noncommuting block trials).
- `<22, 32, 32>` in **11,828** products (beats previous 11,940 by 112; 507,510,784 exact equations, 0 violations, 3 noncommuting block trials).

## Verify from an empty directory
```sh
bash verify_all.sh
```
Requires a C++17 compiler with `__int128_t` support and zlib (`-lz`).
