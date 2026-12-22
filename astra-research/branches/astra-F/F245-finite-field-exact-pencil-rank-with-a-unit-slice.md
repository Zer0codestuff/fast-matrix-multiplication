# F245 — Exact finite-field rank of every square pencil with a nonsingular slice

**Field-only result.** Let (A,B) be a square pencil over F_q with a nonsingular projective slice. Normalize that slice to I and the other to M. Let (k) be the number of invariant factors of (xI-M) not dividing (x^q-x) (not split squarefree), and let (g=sum_{lambda∈F_q}dimker(M-lambda I)), counted with geometric multiplicities. Then
    (R_{F_q}(I,M)=n+max(k,lceil(n-g)/qceil)).

This closes the finite-field formula in the nonsingular-slice case, including noncyclic pencils with residue eigenvalues. It is an application of an established low-rank perturbation theorem, not a new field perturbation theorem. It does NOT imply the p-adic formula for arbitrary noncyclic residue; F233 already shows why that inference is false. F242 and F244 give genuinely local lifts on their respective scopes.

## Proof

A length n+s formula evaluated on all q+1 residue projective points can have at most (s+mathrm{nullity}(xI-M)) vanishing slots at the point x, and at most s at the nonsingular point. Summing the exact one-vanishing-point count per primitive decoder gives (s≥lceil(n-g)/qceil). [Sumi–Miyazaki–Sakata, arXiv:0808.1167, Theorem 3.5](https://arxiv.org/abs/0808.1167) supplies the separate lower (s≥k) over arbitrary fields without the cardinality condition in their upper-bound theorem.

Take (s=max(k,lceil(n-g)/qceil)). For each λ in F_q put (g_λ=dimker(M-λ I)). Choose nonnegative integers (d_λ) with sum n and
    (max(0,g_λ-s)≤d_λ≤g_λ+s).
This is possible since the total lower envelope is ≤g≤n and the total upper envelope is ≥g+qs≥n. Let D be a diagonal matrix with these multiplicities. Write (alpha_1|cdots|alpha_n) and (eta_1|cdots|eta_n) for the invariant factors of M and D, padding by units. The rank-distance condition
    (alpha_imideta_{i+s}) and (eta_imidalpha_{i+s}), for 1≤i≤n−s,
holds. For the first divisibility every (alpha_i) in this range is split squarefree because k≤s. For each linear factor (x-lambda), membership in the α-bank occurs in exactly its last (g_lambda) positions, in the β-bank in exactly its last (d_lambda) positions; their mutual shifted inclusions are exactly the two envelope inequalities. Nonbase factors cause no extra condition in this range, and higher powers in α can only help the second divisibility.

By the rank-distance theorem for similarity invariant factors ([Baragaña–Roca, arXiv:2403.19666, Prop. 4.9, citing the Silva/Thompson results](https://arxiv.org/abs/2403.19666)), M has a rank≤s perturbation with invariant factors β_i. It is split diagonalizable, hence (I,M) has an n-product diagonal part plus ≤s rank-one corrections supported in the second slice. This establishes the upper at the exact same bound.

**Why not generalize by wording alone?** A low-normal-rank *pencil* perturbation need not decompose into as few bilinear products. Further, the crucial field perturbation may change the similarity type of the original lift; the field interlacing argument does not give a rank-s perturbation over Z_p with integral split eigenspaces. The finite rank formula above is independent of which nonsingular slice was chosen, since both sides equal the tensor rank; the proof has no application to a residue pencil with no nonsingular point, except the separately proved F243 cyclic subclass. No publication.

## Independent binary replay

For F2 the three decoder types give the exact median formulation (R(I,M)=\min_C[\operatorname{rank}C+\operatorname{rank}(I+C)+\operatorname{rank}(M+C)]), by aggregating all terms with each decoder and factoring each aggregate matrix. `f245-replay/check_f245_binary.py` enumerates all binary similarity classes through size 4 (2+6+14+34), and checks every possible median C in each class: 2,235,492 exact scores. All match the formula. This uses neither the perturbation theorem nor its proof in the finite tests.
