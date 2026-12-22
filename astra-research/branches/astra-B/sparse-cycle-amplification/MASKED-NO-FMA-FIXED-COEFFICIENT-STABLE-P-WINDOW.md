# A fixed no-FMA circuit can be stable across a whole finite precision window

Local scope corollary of the exact half-grid integral compiler b51c99fa…. Makes the precision-first caveat constructive: a **single fixed coefficient** no-FMA circuit per size can have near-output cost and good actual RNE stability at all precisions in a nontrivial logarithmic-size window, before the eventual asymptotic fixed-circuit lower. Its conditioning at larger p need not remain good. This is not a counterexample to the limit theorem.

## Statement

For the pinned audited affine family, at allowed width 2w≤Q^(1/285000), choose a target integer p₀≥C_ζ log₂ Q large enough. There is a p-independent fixed dyadic affine no-FMA circuit, with p₀ an ordinary precompiled size-dependent design parameter, such that throughout the range
```
      ceil(p₀/2) + C'_ζ log₂ Q ≤ p ≤ p₀
```
it uses 2E+o(E) ordinary p-bit paired products, O(E) arithmetic (all arithmetic at p), and actual relative RMS ≤(1+ζ)u on bounded uniform stored inputs. Choose C_ζ>2 C'_ζ to make the interval length Ω(log Q) when p₀=Θ(log Q). Precision may vary within this window without changing any coefficients. This uses the audited positive polynomial path bound a4efaba2…. Not a claim for a physical IEEE hardware range or all arbitrarily larger p.

## Proof

Fix guard integer b=O(log Q) so all exact coarse integral wire magnitudes and integer operand constants on bounded inputs are below 2^(b−2) (use the pinned growth bound). Set the **fixed** interior shift R=3·2^(e₀−1) with e₀=p₀−1+b−floor(p₀/2). At actual p, the coarse split by RN_p(R+x)−R now has grid
```
          G(p)=2^(ceil(p₀/2)+b−p).
```
The residual is exact via Sterbenz and bounded G(p)/2. Require p≥ceil(p₀/2)+b+2 so input endpoints are preserved and coarse values stay bounded. Coarse exact pregates lie on G(p) with integer magnitudes <2^(p−ceil(p₀/2)−2). This is at most floor(p/2) significant bits for p≤p₀. Products fit p. For the entire integer decoder, the analogous bound after division by G(p)² is <2^(2p−2ceil(p₀/2)−b−2) ≤2^p. Every exact data-dependent wire is therefore representable and the original **ordinary** coarse tape is exact, with no numerical compensation at all.

In the width-2w cross call putting all omitted terms T(X_L,Y_H)+T(X,Y_L) together, use a **fixed** reciprocal power-of-two scale S:
```
      A=[S X_L | S^(−1) X],  B=[S^(−1) Y_H ; S Y_L] .
```
Pick S=Q^O_ζ(1) large so the ordinary p-bit bilinear forward coefficient D (polynomial by the pinned all-wire path bound) satisfies 4D/S²≤ζ/6. Both scaled input bounds are ≤2/S whenever p≥ceil(p₀/2)+b+2log₂ S+O(1). The cross result is then accurate to ≤ζu/6 absolute per output, not because its leading roundoff vanishes, but because all intermediates are bounded at this fixed numerical scale. Add it once at p to the exact coarse result. The pointwise final error is ≤u|T_e|+(1+u)ζu/6. Normalize by exact stored uniform output energy Θ(Ew) (indeed per-entry target variance tends to w/9 and is uniformly bounded below for p≥4); using a slightly larger fixed S if needed proves the relative (1+ζ)u bound for the window. All scalars, including R,S and compiler constants, are fixed through the actual precision sweep. Magnitudes are Q^O(1) when design p₀=Θ(log Q). All formats have p-bit arithmetic with unbounded exponent model as before.

If p rises substantially above the fixed design p₀, the lattice gets finer while the initially fixed shifts do not change; the coarse all-wire exactness argument breaks. This is precisely consistent with the precision-first no-FMA theorem. In particular no extension of that lower can assert a universal O(log Q) onset merely as a function of size while ignoring coefficient height and format policy. The exact-linear finite-p lower already depends on coefficient heights and is for a narrower architecture.
