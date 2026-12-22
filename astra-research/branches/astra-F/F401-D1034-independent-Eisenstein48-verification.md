# F401 — Independent replay of D1034 Eisenstein-integral 4×4 rank 48

PASS. Pin source SHA 6a6049d127a8297d2d493fa9f7b72cd26cd0be689f25c19f88fc8a53182f1ff9. All 2,304 entries are pairs of exact integers in the basis (1,ω), ω²+ω+1=0, and all 48 ordered cyclic U,V,W terms are active. All 4,096 tensor coefficients equal the full 4×4×4 multiplication tensor, target indices (4i+j,4j+k,4k+i). This is a division-free bound over Z[ω], not Z, not a proof of minimal rank, and not a new binary F2 bound.

Independent algorithm: pack each coefficient a+bω as a+73732b modulo 5436481557 = 73732²+73732+1, compute each of the 4,096 coefficients directly by summing 48 products of three packed integers. This ring evaluation is faithful on the required difference range: each unreduced degree-j coefficient is bounded by 48 binom(3,j) 4³; after reduction of ω² and ω³ and subtraction of the target the two absolute coordinates are ≤18433. Since 18433<73732/2 and 18433(1+73732)<5436481557, a vanishing residue forces each coordinate of the difference to be exactly zero. This also catches unresolved carries.

Independent direct F4 XOR and a four-element multiplication table recheck all 4,096 coefficients after reducing coefficients mod2; all 48 remain active there. Reproduce with python3 f401-D1034-replay/verify_modular_evaluation.py. No upload or publication.

