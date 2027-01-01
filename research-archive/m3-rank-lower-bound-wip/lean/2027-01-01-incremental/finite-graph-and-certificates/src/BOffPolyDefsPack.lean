import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases


/- SOURCE AllOffdiagPolyDefs.lean -/
/-! Final polynomial certificate in the all-off-diagonal 333 residual.
This module is independent of the station geometry. Every expression is a
literal polynomial, so the final 68 verified cases will transfer to every
commutative ring without characteristic restrictions. -/
namespace M3AllOffdiag
abbrev Mat3 (R:Type*) := Fin 3 → Fin 3 → R
variable {R:Type*} [Add R] [Sub R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Pow R Nat]

def mul3 (A B:Mat3 R):Mat3 R:=fun i j=>A i 0*B 0 j+A i 1*B 1 j+A i 2*B 2 j
def tr3 (A:Mat3 R):Mat3 R:=fun i j=>A j i
def det3 (A:Mat3 R):R:=
  A 0 0*(A 1 1*A 2 2-A 1 2*A 2 1)-A 0 1*(A 1 0*A 2 2-A 1 2*A 2 0)+A 0 2*(A 1 0*A 2 1-A 1 1*A 2 0)
def adj3 (A:Mat3 R):Mat3 R:=
  !![A 1 1*A 2 2-A 1 2*A 2 1,A 0 2*A 2 1-A 0 1*A 2 2,A 0 1*A 1 2-A 0 2*A 1 1;
    A 1 2*A 2 0-A 1 0*A 2 2,A 0 0*A 2 2-A 0 2*A 2 0,A 0 2*A 1 0-A 0 0*A 1 2;
    A 1 0*A 2 1-A 1 1*A 2 0,A 0 1*A 2 0-A 0 0*A 2 1,A 0 0*A 1 1-A 0 1*A 1 0]

/-- Boolean true is the positive orientation; false is the negative. -/
def nxt (e:Bool) (a:Fin 3):Fin 3:=if e then a+1 else a+2
def prv (e:Bool) (a:Fin 3):Fin 3:=nxt (!e) a

/-- Fourth point (value3) indicates an absent triangular extra. -/
def pos3 (a:Fin 4):Fin 3:=⟨a.val%3,Nat.mod_lt _ (by decide)⟩
def isExtra (a:Fin 4):Bool:=decide (a.val<3)
def th (a:Fin 4) (x:R):R:=if isExtra a then x else 0
def entry (a i:Fin 3):R:=if i=a then 1 else 0

def diff3 (a:Fin 3):Fin 3→R:=
  if a=0 then ![0,1,-1] else if a=1 then ![1,0,-1] else ![1,-1,0]

def dyad (e:Bool) (j:Fin 3):Mat3 R:=fun a b=>diff3 j a*diff3 (nxt e j) b

def shearB (e:Bool) (a:Fin 4) (x:R):Mat3 R:=fun i j=>
  entry j i+th a x*(entry (pos3 a) i-entry (prv e (pos3 a)) i)*entry (prv e (pos3 a)) j

def shearA (e:Bool) (a:Fin 4) (x:R):Mat3 R:=fun i j=>
  (1-th a x)*entry j i-th a x*(entry (pos3 a) i-entry (nxt e (pos3 a)) i)*entry (nxt e (pos3 a)) j

def baseW (e:Bool) (t:Fin 3) (p:R):Mat3 R:=
  if e then
    if t=0 then !![0,-p^2,p^2;0,0,-p^2;0,-p,0]
    else if t=1 then !![0,-p^2,0;-p,0,0;-p^2,p^2,0]
    else !![0,0,-p;p^2,0,-p^2;-p^2,0,0]
  else
    if t=0 then !![0,p,-p;0,0,-p^2;0,-p,0]
    else if t=1 then !![0,0,-p;-p,0,p;-p^2,0,0]
    else !![0,-p^2,0;-p,0,0;p,-p,0]

def mixedQ (e:Bool) (t:Fin 3) (p:R) (a b:Fin 4) (x z:R):Mat3 R:=
  mul3 (mul3 (shearB e a x) (baseW e t p)) (tr3 (shearA e b z))
def mixedD (e:Bool) (a b:Fin 4) (x z:R) (j:Fin 3):Mat3 R:=
  mul3 (mul3 (shearB e a x) (dyad e j)) (tr3 (shearA e b z))
def delta (D:Fin 3→Mat3 R):Mat3 R:=fun i j=>D j i i
def eliminateDiag (Q:Mat3 R) (D:Fin 3→Mat3 R):Mat3 R:=
  let Δ:=delta D
  let A:=adj3 Δ
  let d:=det3 Δ
  let c:=fun j=>A j 0*Q 0 0+A j 1*Q 1 1+A j 2*Q 2 2
  fun h g=>d*Q h g-c 0*D 0 h g-c 1*D 1 h g-c 2*D 2 h g

def Y (e:Bool) (t:Fin 3) (p:R) (a b:Fin 4) (x z:R):Mat3 R:=
  eliminateDiag (mixedQ e t p a b x z) (mixedD e a b x z)

def allowedPair (e:Bool) (a b:Fin 4):Bool:=
  !(isExtra a && isExtra b && (pos3 b==prv e (pos3 a)))
def allowed (e:Bool) (a b c:Fin 4):Bool:=
  allowedPair e a c && allowedPair e b a && allowedPair e c b

def cubicOffdiag (A B C:Mat3 R):R:=
  A 0 1*B 0 1*C 0 1 + A 0 2*B 0 2*C 0 2 +
  A 1 0*B 1 0*C 1 0 + A 1 2*B 1 2*C 1 2 +
  A 2 0*B 2 0*C 2 0 + A 2 1*B 2 1*C 2 1

def terminalPoly (e:Bool) (a b c:Fin 4) (p x y z:R):R:=
  cubicOffdiag (Y e 0 p a c x z) (Y e 1 p b a y x) (Y e 2 p c b z y)

/-! Explicit coordinate formulas that identify the polynomial
certificate with matrix elimination, proved elementwise in the final
assembly module. -/
end M3AllOffdiag
