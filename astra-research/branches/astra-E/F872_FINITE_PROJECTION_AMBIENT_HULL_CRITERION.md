# F872. A finite projection criterion for the missing ambient hull

Private analytic route to F870. This pins weaker algebraic conditions than producing the ambient flat (2,4) family directly; no assertion they follow from the known paired limits. It uses the two TRUE global determinant factors of F701 at full width eight, not formal arbitrary graph data.

Choose one fixed linear projection from a point O of P³ to P² over the DVR. On the horizontal field assume O lies outside whichever true degree-eight determinant factor Δ is used. Suppose the rank-one normal eigenline of F871 can be promoted to the following data on the generic fiber:

1. an integral projected plane curve F of degree eight with normalization of genus ≥9;
2. a height-coordinate section λ rational over THAT curve's function field, not just over a finite spectral extension; its graph lies in Δ and contains lifts of all true short centers;
3. the closure of the graph has special fundamental cycle Γ, the actual pure (4,4) Cartier divisor on the rank-one quadric, with its multiplicities (not only the reduced two rulings).

Then the width-eight arc is impossible.

## Projective extension from the genuine determinant factor

On any standard affine of P², trivialize its height-line O(1). Since O is not on Δ, the coefficient of the highest height-degree z^8 in the homogeneous tensor determinant factor is a nonzero constant on the horizontal field. The equation for λ is thus monic in that affine height. A rational root is regular on the normalization of F by integral closedness, at every point including those over infinity. The resulting section of the pulled-back O_F(1) defines a graph map of the normalization to P³ using the first three projection coordinates and λ. These first three alone are basepoint-free. The graph is birational to F because λ lies in its very function field. Its degree in P³ equals deg F=8, and its arithmetic genus is at least the normalization genus (normalization exact sequence, with nonnegative punctual quotient length).

The flat projective closure W over the DVR has the same degree and Hilbert polynomial: use ε-saturation of the ideal of the horizontal graph. An ideal section of its special subscheme vanishes on Γ at the generic points with their multiplicities by condition 3. Since Γ is a pure Cartier divisor of a smooth surface, its structure sheaf has no nonzero submodule supported at finitely many points; hence the special ideal maps to zero on Γ and W_0 contains Γ scheme-theoretically. Degrees agree, so their structure sheaves differ by a punctual kernel of length e>=0. As Γ is a (2,4) complete intersection of arithmetic genus9, flatness gives p_a(W)=9−e. The normalization hypothesis forces e=0. Thus W_0=Γ exactly, and F870 supplies a common lifted smooth quadric through all actual centers and rules out the arc, even with arbitrarily high poles.

## Open compatibility conditions

A fixed projection from a rank-two short vector is finite on the native quadric (it is a double cover of P²) and is naturally compatible with pushforward of the genuine determinant-factor hypersurfaces. This avoids comparing arbitrary x,y-coordinate projections across affine normal charts. But the native pushforward coker bundle has rank 2 per width, not 1, and its generic deformation need not split into eight constant width blocks. For example for L=O_D(3,0) under the double cover its pushforward has rank2,c1=2,c2=3 (χ(L(k,k))=(k+4)(k+1)); rigidity must not be presumed. It remains to construct the projected F and λ from the actual paired modules and prove both genus and multiplicity statements, rather than lift a purely abstract graph from D_R. A rational normal root on a single formal chart can lie on a multiple algebraic spectral cover; that is precisely why condition 2 is explicit. No claim that current evidence supplies these inputs.
