# F688. Characteristic two also passes the odd-width border-rank bound

Local addendum to F687 (unmodified, SHA-256 a4fe0120905e04bc326667913f063d7be1dd81a477e21c57a76070babab7156f) and the A1553 positive independent audit. This addendum strengthens only the lower-bound field scope. Over the algebraic closure of **any** field, for all positive odd t,
  Rbar(<2,2,t>) >= 3t+1.
In particular the complex border ranks at t=5 and t=7 are exactly 16 and 22, using the two primary Smirnov upper bounds identified in A1553. This is not exact rank or an exponent change; no all-characteristic upper claimed for t=7.

The balanced-factorization criterion of F687 §1 and A1553 checks 1–3 does not use any characteristic restriction. Use instead the slice subspace with basis E=E12, F=E21, G=E11. Direct multiplication gives
  [E,F] = H = diag(1,-1),  [F,G] = F,  [G,E] = E.
This holds, in particular, when H is the identity in characteristic two. In the corresponding three bivector coordinates a,b,c the normalized commutator is
  (a H + b F + c E) tensor I_t,
with determinant q(a,b,c)^t for q=-a^2-bc. The ternary projective conic q=0 is smooth over every algebraically closed field: the b,c derivatives force c=b=0, but at any such projective point a is nonzero and q is nonzero, regardless of the a derivative. A projective plane conic which splits into degree-one factors is singular (the two lines intersect, including a repeated line). Thus q is irreducible in every characteristic. If t is odd, q^t still cannot be a balanced product of two degree-t forms.

Proof for appended scalar diagonal spectators is unchanged (take the active minor). For t even the balanced factorization q^(t/2) q^(t/2) is allowed, and this note does not close even widths.

Primary matching upper bounds over C: Smirnov 2013, DOI 10.7868/S0044466913120168 (t=5), and Smirnov 2015, DOI 10.7868/S0044466915040171 (t=7). Conner–Harper–Landsberg prove the already-known t=3=10 and discuss these bounds. Focused search per F687/A1553 is not a certification of absolute priority. No publication.
