namespace Sp07.Cert

/-- Grid and scaling constants for the pure-kernel SP-07 certificate. -/
def N_val : Nat := 43200
def H_val : Nat := 48
def S_val : Int := 100000000000
def R_val : Int := 392
def B_val : Int := 1000000000000000000000000000000
def K_val : Int := 1000000000000
def W_val : Int := 1000000
def GS_val : Int := 100000000000000
def GS_over_K : Int := 100

/-- Degree-17 Taylor floors `⌊B * cos(1/48)⌋` and `⌊B * sin(1/48)⌋`. -/
def co_val : Int := 999782993960168881824775080674
def si_val : Int := 20831826325142814170106964020

/-- Precomputed scaled polynomial numerators `c_j * 48^j` and `d_j * 48^j`. -/
def c2H2 : Int := -663552
def c3H3 : Int := -16257024
def c4H4 : Int := -6927482880
def c5H5 : Int := 332519178240

def d2H2 : Int := -663552
def d3H3 : Int := -47443968
def d4H4 : Int := -9268494336
def d5H5 : Int := -1662595891200
def d6H6 : Int := 79804602777600

/-- One row of stateless integer certificate witnesses for cell `i` and right endpoint `i + 1`. -/
structure CertRow where
  p : Int
  q : Int
  A : Int
  a : Int
  b : Int
  g : Int
  u : Int
  x : Int
  y : Int
  F : Int
  C : Int
  deriving DecidableEq, Repr

/-- Running state carried sequentially across the 43,200 cells. -/
structure CertState where
  idx     : Nat
  prevQ   : Int
  prevA   : Int
  prevB   : Int
  prevG   : Int
  prevX   : Int
  prevY   : Int
  prevF   : Int
  prevC   : Int
  qFirst  : Int
  qLast   : Int
  sumP    : Int
  sumMinP : Int
  sumQ    : Int
  sumVar  : Int
  sumUpos : Int
  uNeg    : Int
  deriving DecidableEq, Repr

/-- Initial state before cell 0 (`x_0 = B`, `y_0 = 0`, `F_0 = K`, `C_0 = 0`). -/
def initState : CertState :=
  { idx := 0
    prevQ := 0
    prevA := 0
    prevB := 0
    prevG := 0
    prevX := B_val
    prevY := 0
    prevF := K_val
    prevC := 0
    qFirst := 0
    qLast := 0
    sumP := 0
    sumMinP := 0
    sumQ := 0
    sumVar := 0
    sumUpos := 0
    uNeg := 0 }

@[inline] def ile (x y : Int) : Bool := decide (x ≤ y)
@[inline] def ilt (x y : Int) : Bool := decide (x < y)

/-- Pure-integer local verification predicate for cell `i = st.idx` and right endpoint `m = i + 1`. -/
def rowValid (st : CertState) (r : CertRow) : Bool :=
  let i := st.idx
  let m : Int := Int.ofNat (i + 1)
  let m2 := m * m
  let m3 := m2 * m
  let m4 := m2 * m2
  let m5 := m4 * m
  let m6 := m3 * m3
  -- 1. Index and q sign
  let okQ := decide (i < N_val) &&
    (if i + 1 < N_val then ilt 0 r.q else r.q == 0)
  -- 2. Rotation floor check: B * x_{i+1} ≤ co * x_i - si * y_i < B * (x_{i+1} + 1)
  let rx := co_val * st.prevX - si_val * st.prevY
  let ry := si_val * st.prevX + co_val * st.prevY
  let okRot :=
    ile (B_val * r.x) rx && ilt rx (B_val * (r.x + 1)) &&
    ile (B_val * r.y) ry && ilt ry (B_val * (r.y + 1))
  -- 3. Kernel floor checks F_{i+1} and C_{i+1}
  let topF := c2H2 * m3 * r.x + c3H3 * m2 * r.y + c4H4 * m * r.x + c5H5 * r.y
  let denF := 125 * B_val * m5
  let kTopF := K_val * topF
  let okF := ile (denF * r.F) kTopF && ilt kTopF (denF * (r.F + 1))
  let topC := d2H2 * m4 * r.y + d3H3 * m3 * r.x + d4H4 * m2 * r.y + d5H5 * m * r.x + d6H6 * r.y
  let denC := 125 * B_val * m6
  let kTopC := K_val * topC
  let okC := ile (denC * r.C) kTopC && ilt kTopC (denC * (r.C + 1))
  -- 4. Angular diagonal lower bound A_i
  let lq := if i == 0 then r.q else st.prevQ
  let rq := if i + 1 < N_val then r.q else st.prevQ
  let ii : Int := Int.ofNat i
  let dang := (6 * ii * ii + 4 * ii + 1) * rq + (6 * ii * ii + 8 * ii + 3) * lq
  let okA := ile (r.A * dang) (12 * W_val * lq * rq)
  -- 5. Angular pivot positivity and dominance
  let diag := (r.p + st.prevQ + r.q) * W_val
  let wq := W_val * st.prevQ
  let wq2 := wq * wq
  let okAng := ilt 0 r.a &&
    (if i == 0 then ile r.a (diag + r.A)
     else ile (r.a * st.prevA + wq2) ((diag + r.A) * st.prevA))
  -- 6. Radial pivot sign and dominance (unique negative pivot at i = 117)
  let okBsign := if i == 117 then ilt r.b 0 else ilt 0 r.b
  let okRad := okBsign &&
    (if i == 0 then ile r.b diag
     else if ilt 0 st.prevB then ile (r.b * st.prevB + wq2) (diag * st.prevB)
     else let bn := -st.prevB; ile (r.b * bn - wq2) (diag * bn))
  -- 7. Forward-solve residual |κ_i - κ'_i| ≤ 1 / (2 * GS)
  let wt := st.prevF - r.F
  let base := wt * GS_over_K
  let okG :=
    if i == 0 then r.g == base
    else
      let diff := (r.g - base) * st.prevB - wq * st.prevG
      let absB := if ilt 0 st.prevB then st.prevB else -st.prevB
      ile (-absB) (2 * diff) && ile (2 * diff) absB
  -- 8. Schur bound u_i
  let g2 := r.g * r.g
  let okU :=
    if i == 117 then ile (r.u * (-r.b)) g2
    else ile g2 (r.u * r.b)
  okQ && okRot && okF && okC && okA && okAng && okRad && okG && okU

/-- State transition after cell `i = st.idx`. -/
def nextState (st : CertState) (r : CertRow) : CertState :=
  let i := st.idx
  { idx := i + 1
    prevQ := r.q
    prevA := r.a
    prevB := r.b
    prevG := r.g
    prevX := r.x
    prevY := r.y
    prevF := r.F
    prevC := r.C
    qFirst := if i == 0 then r.q else st.qFirst
    qLast := if i == N_val - 2 then r.q else st.qLast
    sumP := st.sumP + r.p
    sumMinP := st.sumMinP + (if ilt r.p 0 then r.p else 0)
    sumQ := st.sumQ + r.q
    sumVar := st.sumVar + (if ilt r.C st.prevC then st.prevC - r.C else r.C - st.prevC)
    sumUpos := if i == 117 then st.sumUpos else st.sumUpos + r.u
    uNeg := if i == 117 then r.u else st.uNeg }

/-- Single checked step. -/
def checkStep (st : CertState) (r : CertRow) : Option CertState :=
  if rowValid st r then some (nextState st r) else none

/-- Sequential pure-kernel checker over a chunk of rows. -/
def checkChunk (st : CertState) : List CertRow → Option CertState
  | [] => some st
  | r :: rs =>
    match checkStep st r with
    | some st' => checkChunk st' rs
    | none => none

theorem checkChunk_append (st : CertState) (l1 l2 : List CertRow) :
    checkChunk st (l1 ++ l2) = (checkChunk st l1).bind (fun st' => checkChunk st' l2) := by
  induction l1 generalizing st with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, checkChunk]
    cases h : checkStep st r with
    | none => rfl
    | some st' => exact ih st'

theorem checkChunk_append_eq {st st1 st2 : CertState} {l1 l2 : List CertRow}
    (h1 : checkChunk st l1 = some st1) (h2 : checkChunk st1 l2 = some st2) :
    checkChunk st (l1 ++ l2) = some st2 := by
  rw [checkChunk_append, h1]; exact h2

end Sp07.Cert
