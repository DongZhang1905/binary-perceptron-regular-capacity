import Std

/-!
# Integer arithmetic for the bounded stationary cells of Appendix C

Each coefficient vector represents a homogeneous polynomial in x and t,
where x = 1 - t. Binomial coefficients are included in the vector.
The three residual polynomials have degree five. The real interpretation
and the derivative identities are proved separately.
-/

set_option autoImplicit false

namespace RegularCapacity.Stationary

structure P3 where
  (a0 a1 a2 a3 : Int)

structure P4 where
  (a0 a1 a2 a3 a4 : Int)

structure P5 where
  (a0 a1 a2 a3 a4 a5 : Int)

def P3.times (p : P3) (a b : Int) : P4 :=
  ⟨a * p.a0, a * p.a1 + b * p.a0,
    a * p.a2 + b * p.a1,
    a * p.a3 + b * p.a2, b * p.a3⟩

def P4.times (p : P4) (a b : Int) : P5 :=
  ⟨a * p.a0, a * p.a1 + b * p.a0,
    a * p.a2 + b * p.a1,
    a * p.a3 + b * p.a2,
    a * p.a4 + b * p.a3, b * p.a4⟩

def P5.sub (p q : P5) : P5 :=
  ⟨p.a0 - q.a0, p.a1 - q.a1, p.a2 - q.a2, p.a3 - q.a3,
    p.a4 - q.a4, p.a5 - q.a5⟩

def P5.scale (p : P5) (w : Int) : P5 :=
  ⟨w * p.a0, w * p.a1, w * p.a2, w * p.a3, w * p.a4, w * p.a5⟩

def P5.good (p : P5) : Bool :=
  decide (0 ≤ p.a0) && decide (0 ≤ p.a1) && decide (0 ≤ p.a2) &&
  decide (0 ≤ p.a3) && decide (0 ≤ p.a4) && decide (0 ≤ p.a5)

/-- The controls in v are actual Bernstein controls, before multiplication by
the binomial coefficients. The cell starts at k / 40. -/
structure Cell where
  k : Int
  l : Int
  r : Int
  v : P5

/-- Common denominator for the height, including the last derivative.
At the last knot 181/40, (2/y - y)/200 = -29561/1448000. -/
def heightDen : Int := 1448000 * 10^15
def volDen : Int := 10^7

def decode (k l r b0 b1 b2 b3 b4 b5 : Int) : Cell :=
  let z := 1448000
  let deriv := if k == 180 then -29561 * b4 else z * b5
  ⟨k, l, r, ⟨z*b0, z*(b0+b1), z*b2, z*b3, z*b4-deriv, z*b4⟩⟩

def Cell.height (c : Cell) : P5 :=
  let v := c.v
  ⟨v.a0, 5*v.a1, 10*v.a2, 10*v.a3, 5*v.a4, v.a5⟩

def Cell.first (c : Cell) : P4 :=
  let v := c.v
  ⟨v.a1-v.a0, 4*(v.a2-v.a1), 6*(v.a3-v.a2), 4*(v.a4-v.a3), v.a5-v.a4⟩

def Cell.second (c : Cell) : P3 :=
  let v := c.v
  ⟨v.a2-2*v.a1+v.a0, 3*(v.a3-2*v.a2+v.a1),
    3*(v.a4-2*v.a3+v.a2), v.a5-2*v.a4+v.a3⟩

def cube : P3 := ⟨1, 3, 3, 1⟩

def Cell.obstacle (c : Cell) : P5 :=
  let a := volDen - c.l
  let b := volDen - c.r
  (c.height.scale (volDen * volDen)).sub (((cube.times a b).times a b).scale heightDen)

/-- Coefficients of -2H - yH', multiplied by heightDen. -/
def Cell.drift (c : Cell) : P5 :=
  (c.height.scale (-2)).sub ((c.first.times c.k (c.k+1)).scale 5)

/-- Coefficients of -2H - yH' - σ²H'', multiplied by heightDen * volDen². -/
def Cell.generator (c : Cell) : P5 :=
  (c.drift.scale (volDen * volDen)).sub
    (((c.second.times c.l c.r).times c.l c.r).scale 32000)

def Cell.good (c : Cell) : Bool :=
  c.obstacle.good && c.drift.good && c.generator.good &&
  decide (0 ≤ c.l) && decide (c.l ≤ volDen) &&
  decide (0 ≤ c.r) && decide (c.r ≤ volDen) &&
  decide (0 < c.v.a0) && decide (0 < c.v.a1) &&
  decide (0 < c.v.a2) && decide (0 < c.v.a3) &&
  decide (0 < c.v.a4) && decide (0 < c.v.a5)

def Cell.matchesNext (c d : Cell) : Bool :=
  decide (c.k + 1 = d.k) && decide (c.r = d.l) &&
  decide (c.v.a5 = d.v.a0) && decide (c.v.a5 - c.v.a4 = d.v.a1 - d.v.a0)

end RegularCapacity.Stationary
