import RegularCapacity.Start.Replica

/-!
# A pointwise variance estimate for the gradient of a Gaussian average
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Start

open MeasureTheory Filter Topology Set
open Columns Flow Connector Retiming
open Smoothing (normal)
open scoped Real
variable {M N K : Law} {P : Columns.Path} {F H : Signal}
variable {x y z r t a b : ℝ} {f g : ℝ → ℝ}

open Smoothing (energy)

theorem square_int (hf : Payoff f) : Integrable (fun x => f x ^ 2) normal := by
  simp only [sq]
  exact (integ hf.meas hf.bound).mul_bdd hf.meas.aestronglyMeasurable
    (Eventually.of_forall hf.bound)

def slope (f : ℝ → ℝ) := ∫ j, j * f j ∂normal

theorem regression (hf : Payoff f) :
    (∫ j, f j ∂normal)^2 + slope f ^ 2 ≤ energy f := by
  let m := ∫ j, f j ∂normal
  let d := slope f
  have hi : Integrable f normal := integ hf.meas hf.bound
  have hj : Integrable (fun j => j*f j) normal :=
    Smoothing.first.mul_bdd hf.meas.aestronglyMeasurable (Eventually.of_forall hf.bound)
  have hx : Integrable (fun j => j) normal := Smoothing.first
  have hs : Integrable (fun j => j^2) normal := Smoothing.square.integrable_sq
  have hu := (hi.const_mul (2*m)).add (hj.const_mul (2*d))
  have hv := (square_int hf).add (integrable_const (m^2))
  have hw := (hx.const_mul (2*m*d)).add (hs.const_mul (d^2))
  have h := integral_mono hu (hv.add hw) (by
    intro j
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (f j-m-d*j)])
  rw [integral_add' (hi.const_mul (2*m)) (hj.const_mul (2*d)),integral_add' hv hw,
    integral_add' (square_int hf) (integrable_const (m^2)),
    integral_add' (hx.const_mul (2*m*d)) (hs.const_mul (d^2))] at h
  rw [integral_const_mul (2*m*d) (fun j : ℝ => j),Smoothing.zero] at h
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul,
    Smoothing.second] at h
  unfold energy slope
  dsimp [m,d,slope] at h
  linarith only [h]

theorem average_eq (hg : Payoff g) (hb : 0 < b) (a x : ℝ) :
    average a b g x = Heat.conv Heat.k g (b^2) (a*x) := by
  rw [Heat.normal_eq hg.meas (sq_pos_of_pos hb), Real.sqrt_sq hb.le]
  rfl

theorem average_deriv (hg : Payoff g) (hb : 0 < b) (a x : ℝ) :
    HasDerivAt (average a b g) (Heat.conv Heat.kx g (b^2) (a*x) * a) x := by
  rw [show average a b g = (Heat.conv Heat.k g (b^2)) ∘ (fun w => a*w) from
    funext (average_eq hg hb a)]
  simpa only [mul_one] using
    (Heat.first hg.growth (sq_pos_of_pos hb) (a*x)).comp x ((hasDerivAt_id' x).const_mul a)

theorem average_cont (hg : Payoff g) (hb : 0 < b) (a : ℝ) :
    Continuous (average a b g) :=
  continuous_iff_continuousAt.mpr fun x => (average_deriv hg hb a x).continuousAt

theorem derivative_cont (hg : Payoff g) (hb : 0 < b) (a : ℝ) :
    Continuous (deriv (average a b g)) := by
  rw [show deriv (average a b g) = fun x => Heat.conv Heat.kx g (b^2) (a*x) * a from
    funext fun x => (average_deriv hg hb a x).deriv]
  have hc : Continuous (Heat.conv Heat.kx g (b^2)) :=
    continuous_iff_continuousAt.mpr fun x => (Heat.second hg.growth (sq_pos_of_pos hb) x).continuousAt
  exact (hc.comp (continuous_const.mul continuous_id)).mul continuous_const

theorem derivative_eq (hg : Payoff g) (hb : 0 < b) (a x : ℝ) :
    b * deriv (average a b g) x = a * slope (fun j => g (a*x+b*j)) := by
  rw [(average_deriv hg hb a x).deriv,Heat.normal_first hg.meas (sq_pos_of_pos hb),
    Real.sqrt_sq hb.le]
  simp only [div_mul_eq_mul_div,integral_div,slope]
  field_simp

end RegularCapacity.Start
end
