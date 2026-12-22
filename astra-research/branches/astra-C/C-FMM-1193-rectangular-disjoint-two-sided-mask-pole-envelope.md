# C1193 — disjoint two-sided masks admit the same projector/Smith pole envelope

Internal delta to C1192 (one side), not an unrestricted masked border lower. Let short sizes be a,b≥2, width t, q=a+b−1, p=a−1, δ=binom(q−1,p). Impose c_B independent linear input omissions in the long B side and c_C independent output omissions in C. Their physical width supports are disjoint: after a common width basis, choose disjoint constant width blocks W_B,W_C in which the respective omissions occur, with no omission on the other side of a given block and a remaining ordinary width block. This includes arbitrary physical ranks of the masks within their own blocks. Allow split formal variations preserving this separation. Define

```
 R0 = qt δ − c_B binom(q,p) − c_C binom(q,p+1),
 H  = abt − a c_B − b c_C,
 r  = ceil(R0/δ),        s=rδ−R0,
 c  = (a−1)(b−1),       k=ceil((H−r)/c).
```

Assume a length-r Laurent tape of error m>0 and k>s. Then `P≥2m` if s=0 or1, and `P≥[2−(s−1)/(k−1)]m` if s≥2. The sharper formula with minimum contracted-overlap order d<m is `2m−(s−1)(m−d)/(k−1)`, and d≥m gives 2m. The retained target's elementary Koszul rank is R0. Example 22-width t with 1+1 complementary single-line cut: r=3t−3, s=0 and H−r=t−1, so t≥2 forces P≥2m at saturation. This remarks on unresolved higher-width saturation, not on the known separate F831/F821 non-saturation low widths or on the next length r+1. The hypotheses do not include arbitrary opposed overlaps.

## Key new interface: a reflexive generalized inverse, not inversion of the masked map

At each safe short quotient, the native full K is invertible and width-diagonal. Let i_B,p_B be inclusion and projection onto the retained source in its full space, and i_C,p_C inclusion and projection onto retained output in its full space. The native masked K0=p_C K i_B has rank R0. The width separation implies `J0=p_B K^-1 i_C` has rank R0 and is a reflexive generalized inverse:

```
 K0 J0 K0=K0,           J0 K0 J0=J0.
```

Check on the three width blocks: the ordinary inverse, a left inverse of an injective B-only restriction, and a right inverse of a surjective C-only quotient. Since rank R0 is constant on the safe open, choose the split image/kernel frames induced by the idempotents K0 J0 and J0 K0. For the actual masked Koszul K' approximate to order m, invert only the R0×R0 pivot block between these fixed frames, and extend its inverse by zero on the fixed complement. This gives `J'=J0+O(ε^m)` with rank R0 and `J' K' J'=J'` **even if K' has rank >R0**. (In normalized block coordinates it is diag of the inverse pivot and zero.) For `K'=U D V` from the r expanded term slots, `V J' U D` is idempotent and has rank exactly R0: its rank is ≤rank J', and `J'=J' U D V J'` forces its R0-dimensional effective source/sink to stay full in the factorization. Equivalently `K' J' K'` has rank R0, and is U D times this projector times V. Thus the complement has rank s. Replacing J' by J0 in its exterior sandwich incurs only O(ε^m), and J0 pairs the same extended physical B_i and C_j with the **full native inverse**, allowing the same Chow-residue scalar extraction as C1192. No assertion that a singular whole masked map itself has an invertible full native extension of its actual rank.

All details of the diagonal slack test `P_i≥min(d,m)`, and the k-minor bound `s d+(k−s)m` for k>s, now apply identically. When d≥m the integral overlap correction already has order m. For d<m choose generic common physical pivot/frame so every required scalar block retains minimum order d. Smith gives its k-th valuation at least `m−(s−1)(m−d)/(k−1)` when s≥1, and all entries O(m) when s=0.

## The moving-center and crossed flatten interfaces

A projected short ray kill at tape length r leaves at most `(r−1)δ<R0`. For any moved center whose Chow value has order d_i<m, the native masked map remains robustly rank ≥R0 under O(ε^m): in the B-only block restrict the full inverse identity `f K^-1 K=f I` through its split inclusion; in the C-only block use the dual right-inverse version through its split quotient; ordinary widths use the full identity. More explicitly, form global matrices L,R of appropriate rectangular sizes selecting the whole retained B-only source, whole retained C-only target, and all ordinary coordinates: on B-only use `L=f p_B K^-1`, R=identity; on C-only L=identity, `R=f K^-1 i_C`; on ordinary use `L=f K^-1`, R=identity. Outputs on this block diagonal core give `L K0 R=f I_(R0)` while all L,R remain integral (native simple Chow pole). The same product on the perturbed K' is invertible after dividing by f as d_i<m; cross-block errors remain O(m). This forces every primitive short ray rank one to order m by F851's one-moving-center divisor construction.

In the crossed flattening the full target is identity of size abt, with B row omissions of dimension a c_B in W_B and C column omissions of dimension b c_C in W_C. Restrict its rows/columns to the matching surviving intersection of dimension H; square native identity and perturbed `I+O(m)`. In the correction intermediary the row insertions are zero in the deleted B row directions (terms extended by zero), and column functionals vanish on the deleted C column directions. Since the deleted directions are in disjoint widths, a common projection onto the surviving intersection does not modify their product: `B (I−P_B−P_C) C=B C` as `P_B C=0` and `B P_C=0` in the correction notation. Therefore the internal overlap block matrix before O(m) is assembled from the same scalar blocks recovered from J0. The correction after making short heads literally rank one misses H−r dimensions; each block below the pole threshold has only k−1 low directions, with total rank ≤c(k−1). The same `I−XY`/`I−YX` kernel correspondence contradicts H−r. No issue from different retained source and target dimensions or from masks physically of rank two; only the disjoint width decomposition is used.
