import RegularCapacity.Midpoint.Link

/-!
# A second moment inequality from two orthogonal conditional projections
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Midpoint

open MeasureTheory Filter Topology Set
open Columns Flow Connector Retiming
open Smoothing (normal)
open scoped Real
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y : Ω → ℝ} {M N K : Law} {F H : Signal}
variable {x y z : ℝ} {P : Columns.Path}

variable {A B : Ω → ℝ}

theorem mul_int (hx : Bounded μ X) (hy : Bounded μ Y) :
    Integrable (fun ω => X ω * Y ω) μ :=
  hx.int.mul_bdd hy.measurable.aestronglyMeasurable hy.bound

theorem variance (hx : Bounded μ X) (hy : Bounded μ Y)
    (ha : Bounded μ A) (hb : Bounded μ B)
    (hxx : Cov μ X X = x) (hyy : Cov μ Y Y = z)
    (haa : Cov μ A A = y) (hbb : Cov μ B B = y)
    (hay : Cov μ A Y = y) (hby : Cov μ B Y = y)
    (hxy : Cov μ X Y = x) (hxa : Cov μ X A = x) (hxb : Cov μ X B = x)
    (hab : Cov μ A B = x) : 2*y ≤ x + z := by
  have hp : ∀ ω, 2 * ((A ω * Y ω + B ω * Y ω) + (X ω * A ω + X ω * B ω)) ≤
      (X ω * X ω + Y ω * Y ω) + (A ω * A ω + B ω * B ω) +
        2 * (X ω * Y ω + A ω * B ω) := by
    intro ω
    linarith only [sq_nonneg (Y ω - A ω - B ω + X ω)]
  have h₁ := (mul_int ha hy).add (mul_int hb hy)
  have h₂ := (mul_int hx ha).add (mul_int hx hb)
  have h₃ := (mul_int hx hx).add (mul_int hy hy)
  have h₄ := (mul_int ha ha).add (mul_int hb hb)
  have h₅ := (mul_int hx hy).add (mul_int ha hb)
  have h := integral_mono ((h₁.add h₂).const_mul 2)
    ((h₃.add h₄).add (h₅.const_mul 2)) hp
  rw [integral_const_mul,integral_add' h₁ h₂,integral_add' (h₃.add h₄) (h₅.const_mul 2),
    integral_add' h₃ h₄,integral_const_mul,
    integral_add' (mul_int ha hy) (mul_int hb hy),integral_add' (mul_int hx ha) (mul_int hx hb),
    integral_add' (mul_int hx hx) (mul_int hy hy),integral_add' (mul_int ha ha) (mul_int hb hb),
    integral_add' (mul_int hx hy) (mul_int ha hb)] at h
  unfold Cov at hxx hyy haa hbb hay hby hxy hxa hxb hab
  linarith

omit [IsProbabilityMeasure μ] in
theorem self (hp : MeasurePreserving X μ M.μ) : Cov μ X X = M.moment := by
  simp only [Cov,← sq]
  exact Polarization.pull hp M.sq_integrable.aestronglyMeasurable

end RegularCapacity.Midpoint
end
