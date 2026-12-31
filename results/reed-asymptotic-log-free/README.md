# Asymptotic Reed's conjecture with a log-free O(sqrt(Delta)) error in the linear clique regime

31 December 2026. For every finite simple graph $G$ with maximum degree at most $D\ge2$ and clique number at most $w\ge1$ (with no restriction on $|V(G)|$), [PROOF.md](PROOF.md) proves:

```math
\chi(G)\le \left\lceil\frac{D+w}{2}\right\rceil + 21\min\left\{\frac{D}{\sqrt w},\, D^{2/3}\right\}.
```

## Highlights and transparent prior-art scope

- **Log-free linear-clique error (Theorem 1):** whenever $w\ge cD$, the additive error is at most $21\sqrt{D/c}$ with no logarithmic factor; uniformly over all $w$ it is at most $21 D^{2/3}=o(D)$.
- **Gap form (Corollary 2):** for $g=\Delta(G)+1-\omega(G)\ge1$ and $\omega(G)\ge c(\Delta(G)+1)$ ($0<c\le 2/3$), $\chi(G)\le\lceil(\Delta+1+\omega)/2\rceil+37\sqrt{g/c}$ (using King 2011).
- **Every weight below $1/2$ (Corollary 3):** for every fixed $\varepsilon<1/2$, $\chi(G)\le\lceil(1-\varepsilon)(\Delta+1)+\varepsilon\omega\rceil$ for all sufficiently large $\Delta$ (with $C_5$ blow-ups showing $\varepsilon>1/2$ is impossible).
- **Prior art:** Wu and Peng (Zenodo 25115320, 12 December 2026, unrefereed) previously stated the asymptotic Reed conjecture and Corollary 3 with error $O(\sqrt{\Delta}\log\Delta)$ (and $O(\sqrt{g}\log 2g)$ in the gap), as well as the $w=o(D)$ case; Murff and Arsiwalla (`arXiv:2612.39835`, 23 December 2026) proved $\varepsilon=1/4$ for all $\Delta$. What is new here is removing the logarithmic factor in the linear clique regime via a chain-end joint clique bound ($|\Gamma|+N\le w$) and quadratic recursion, giving a smaller explicit error whenever $w>D/(6241\lceil\log_2 D\rceil)^2$ (and for every $w$ when $D\le 10^{34}$).

## Verification

Run from this directory using only the Python 3 standard library:

```sh
bash replay.sh
```

[verify.py](verify.py) checks Lemmas 1-4 and the factorial-moment step in exact rational arithmetic over 756 non-$k$-colorable graphs (88,978 pointwise checks), tests Lemma 5 and inequalities (7)-(9) across 2,262 pairs $(D,w)$ up to $D=2^{34}$, verifies $C_5$ blow-ups, and confirms 4 negative controls fail.

## Status

- **Lean 4 formalization (complete):** [formalization/reed-log-free](../../formalization/reed-log-free/README.md) machine-verifies Theorem 1, the log-free linear-clique bound, the uniform and general asymptotic Reed conjecture, and the $C_5$ blow-up sharpness bound (22 exported theorems, 5,075 lines, 6,773 Lake jobs, 0 `sorry`, `[propext, Classical.choice, Quot.sound]` only). Corollaries 2 and 3 (which invoke King 2011 and Reed 1998) remain text-only; independent external peer review is pending.
