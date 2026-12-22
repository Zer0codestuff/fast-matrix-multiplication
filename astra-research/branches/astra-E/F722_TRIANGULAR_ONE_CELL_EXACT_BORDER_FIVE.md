# F722. Five-product approximate witness for one triangular masked cell

Local exact example of F718 in all characteristics. Not an algorithm for the full 2×2 square tensor. The common first input is a,b,c,d, and the second input is x,y,w. The three outputs are
  a x + b y + d w,   c x + d y,   c w.
This is F718 with t=m=1, active 2×2 and one new input/output, alpha=e_21 and upward coupling e_22 to first active row. So its lower bound is 5.

Use z as a polynomial indeterminate, ε as the approximation parameter. Form one product
  (ε² a + ε² b z + c z² + d z³) (x + y z⁴ + ε^(-1) w z)
modulo z^5−1. Read out
  ε^(-2)[z⁰] + ε[z⁴],
  [z²],
  ε[z³].
Exact expansion gives the desired outputs plus, respectively, ε³ a y, ε b w, ε d x. For an explicit five-evaluation implementation in every characteristic, reduce the product instead modulo z^5−1+ε^4 z. Over the algebraic closure of K((ε)) this modulus is square-free: if char≠5 its discriminant is already nonzero at ε=0, and if char=5 its derivative is ε^4. Thus evaluating at its five distinct roots and interpolating multiplies with five scalar products. The changed reduction affects only powers z^5 up to z^7 and introduces ε^4 times weighted coefficients of valuation at least −1, followed by at worst ε^(-2) in output; it changes only positive-order error terms. This exhibits geometric border rank≤5 and matches the F718 lower.

A direct attempt to pack t copies via a single cyclic product of size 4t+1 with the same two merged native coordinates per cell and freely placed adjacent satellite pairs did not extend this witness. F721 complete finite scout at t=2..10 found no exact cover surviving even the elementary opposite-pair tests in that model. Consequently this example does not suggest an unrestricted rank bound 4t+1 by simple repetition/compression. The F715/F716 negative full-width upper scout is distinct.
