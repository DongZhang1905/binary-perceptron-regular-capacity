import RegularCapacity.Regret.Run
import RegularCapacity.Exact.Blocks

/-!
# Executable simplex projection and floor quantization on rational vectors
-/
set_option autoImplicit false
section
namespace RegularCapacity.RationalGame

open MeasureTheory Filter Topology Set
open Exact (V real real_apply save save_eq)
variable {n k j m : ℕ} {v w : V n} {b ε D : ℚ}

def mass (v : V n) (a : ℚ) : ℚ := ∑ i, max (v i - a) 0

def active (v : V n) := Finset.univ.filter fun i => mass v (v i) < 1

def offset (v : V n) : ℚ := ((∑ i ∈ active v, v i)-1)/(active v).card

def water (v : V n) : V n :=
  let a := offset v
  save fun i => max (v i - a) 0

def clip (ε D : ℚ) (v : V n) : V n := save fun i => min D (max ε (v i))
def quant (δ : ℚ) (v : V n) : V n := save fun i => (⌊v i / δ⌋ : ℚ)*δ

theorem cast_mass (v : V n) (a : ℚ) : (mass v a : ℝ) = Regret.mass (real v) a := by
  simp [mass,Regret.mass,real_apply]

theorem active_eq (v : V n) : active v = Regret.active (real v) := by
  unfold active Regret.active
  refine Finset.filter_congr fun i _ => ?_
  rw [real_apply,← cast_mass,← Rat.cast_one (α := ℝ),Rat.cast_lt]

theorem cast_offset (v : V n) : (offset v : ℝ) = Regret.offset (real v) := by
  simp [offset,Regret.offset,active_eq,real_apply]

theorem cast_water (v : V n) : real (water v) = Regret.water (real v) := by
  funext i
  simp [water,save_eq,Regret.water,real_apply,cast_offset]

theorem cast_clip (ε D : ℚ) (v : V n) : real (clip ε D v) = Regret.clip ε D (real v) := by
  funext i
  simp [clip,save_eq,Regret.clip,real_apply]

theorem cast_quant (δ : ℚ) (v : V n) : real (quant δ v) = Regret.quant δ (real v) := by
  funext i
  simp only [quant,save_eq,real_apply,Regret.quant,Rat.cast_mul,Rat.cast_intCast]
  rw [← Rat.cast_div,Rat.floor_cast]

theorem cast_ceil (x : ℚ) : ⌈x⌉₊ = ⌈(x:ℝ)⌉₊ := by
  have all (k : ℕ) : ⌈x⌉₊ ≤ k ↔ ⌈(x:ℝ)⌉₊ ≤ k := by
    rw [Nat.ceil_le,Nat.ceil_le,← Rat.cast_natCast (α := ℝ),Rat.cast_le]
  exact le_antisymm ((all _).mpr le_rfl) ((all _).mp le_rfl)

end RegularCapacity.RationalGame
end

/-!
# Rational constants and both directions of the projected algorithm
-/
set_option autoImplicit false
section
namespace RegularCapacity.RationalGame

open MeasureTheory Filter Topology Set
open Exact (V real real_apply save save_eq)
variable {n k j m : ℕ} {v w : V n} {b ε D : ℚ}

def radius (n : ℕ) (D : ℚ) : ℚ := 2+n*D
def normBound (n : ℕ) (ε D : ℚ) : ℚ := 10*n*(D^2/ε^2)
def rate (n : ℕ) (ε D : ℚ) : ℚ := ε / normBound n ε D ^ 2
def tick (n : ℕ) (ε D : ℚ) : ℚ := ε / (n*(1+radius n D))
def rounds (n : ℕ) (ε D : ℚ) := ⌈(radius n D)^2*(normBound n ε D)^2 / ε^2⌉₊

def down (b : ℚ) (s w e : V n) : V n :=
  fun i => b*(w i*((1-e i/(s i)^2)/2))

def payoff (b : ℚ) (s e g : V n) : V n :=
  fun i => b*((s i+e i/s i)/2)-g i

def nextScale (b ε D : ℚ) (s w e : V n) :=
  clip ε D (s-rate n ε D • quant (tick n ε D) (down b s w e))

def nextWeight (b ε D : ℚ) (s w e g : V n) :=
  water (w-rate n ε D • quant (tick n ε D) (-payoff b s e g))

def value (b : ℚ) (s w e g : V n) := w ⬝ᵥ payoff b s e g

theorem cast_rounds (n : ℕ) (ε D : ℚ) :
    rounds n ε D = Regret.rounds n ε D := by
  simp only [rounds,cast_ceil,Regret.rounds,radius,normBound,Regret.radius,Regret.Kmax,
    Regret.majorant]
  push_cast
  rfl

theorem cast_rate (n : ℕ) (ε D : ℚ) : (rate n ε D : ℝ) = Regret.rate n ε D := by
  simp [rate,normBound,Regret.rate,Regret.Kmax,Regret.majorant]

theorem cast_tick (n : ℕ) (ε D : ℚ) : (tick n ε D : ℝ) = Regret.tick n ε D := by
  simp [tick,radius,Regret.tick,Regret.radius]

open ScaleGame

theorem cast_down (b : ℚ) (s w e : V n) : real (down b s w e) = (b:ℝ) • slopes (real s) (real w) (real e) := by
  funext i
  simp [real_apply,down,slopes,J]

theorem cast_payoff (b : ℚ) (s e g : V n) : real (payoff b s e g) =
    costVector b (real s) (real e) (real g) := by
  funext i
  simp [real_apply,payoff,costVector,heights,H]

theorem cast_scale (b ε D : ℚ) (s w e : V n) :
    real (nextScale b ε D s w e) = Regret.nextScale b ε D (real s) (real w) (real e) := by
  rw [nextScale,cast_clip,Exact.real_sub,Exact.real_scale,cast_quant,cast_tick,cast_rate,cast_down]
  rfl

theorem cast_weight (b ε D : ℚ) (s w e g : V n) :
    real (nextWeight b ε D s w e g) =
      Regret.nextWeight b ε D (real s) (real w) (real e) (real g) := by
  rw [nextWeight,cast_water,Exact.real_sub,Exact.real_scale,cast_quant,cast_tick,cast_rate,
    Exact.real_neg,cast_payoff]
  rfl

theorem cast_value (b : ℚ) (s w e g : V n) :
    (value b s w e g : ℝ) = real w ⬝ᵥ costVector b (real s) (real e) (real g) := by
  rw [← cast_payoff]
  simp only [value,dotProduct,Rat.cast_sum,Rat.cast_mul,real_apply]

end RegularCapacity.RationalGame
end
