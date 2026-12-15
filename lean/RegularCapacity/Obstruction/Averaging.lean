import RegularCapacity.Spectral.Conditioning
import RegularCapacity.Obstruction.Raw
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Common translations preserve the Lipschitz constant
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {m n L : ℝ} {A B : Matrix ι κ ℝ} {x y : κ → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem dot_bound (x y : κ → ℝ) : x ⬝ᵥ y ≤ length x * length y := by
  rw [length,length,← Real.sqrt_mul (energy_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (sq_dot_le _ _))

theorem length_of_dot {R : ℝ} (hr : 0 ≤ R) (x : κ → ℝ)
    (h : ∀ y, x ⬝ᵥ y ≤ R*length y) : length x ≤ R := by
  have he : energy x ≤ R*length x := by simpa only [dotProduct,energy,pow_two] using h x
  by_contra! hn
  have h' := mul_lt_mul_of_pos_right hn (hr.trans_lt hn)
  rw [← sq,length_sq] at h'
  exact not_lt_of_ge he h'

theorem average_bound {f : Ω → κ → ℝ} (hf : ∀ j, Integrable (fun ω => f ω j) μ)
    {R : ℝ} (hr : 0 ≤ R) (h : ∀ ω, length (f ω) ≤ R) :
    length (fun j => ∫ ω, f ω j ∂μ) ≤ R := by
  apply length_of_dot hr
  intro y
  have hi (j : κ) (_ : j ∈ Finset.univ) : Integrable (fun ω => f ω j * y j) μ :=
    (hf j).mul_const _
  have hd : Integrable (fun ω => (f ω) ⬝ᵥ y) μ := integrable_finsetSum _ hi
  have hd' : (fun j => ∫ ω, f ω j ∂μ) ⬝ᵥ y = ∫ ω, (f ω) ⬝ᵥ y ∂μ := by
    rw [dotProduct]
    simp only [dotProduct,integral_finsetSum _ hi,integral_mul_const]
  rw [hd']
  have hb : ∀ ω, (f ω) ⬝ᵥ y ≤ R*length y := fun ω =>
    (dot_bound _ _).trans (mul_le_mul_of_nonneg_right (h ω) (length_nonneg _))
  simpa using integral_mono hd (integrable_const (R*length y)) hb

def average (μ : Measure Ω) (D : Ω → Matrix ι κ ℝ)
    (n : ℝ) (F : Matrix ι κ ℝ → κ → ℝ) (X : Matrix ι κ ℝ) (j : κ) :=
  ∫ ω, raw n F (X+D ω) j ∂μ

theorem raw_integrable {D : Ω → Matrix ι κ ℝ} (hd : Measurable D)
    {F : Matrix ι κ ℝ → κ → ℝ} (hF : LipschitzOutput n L F) (X : Matrix ι κ ℝ)
    (j : κ) : Integrable (fun ω => raw n F (X+D ω) j) μ := by
  have hc := (raw_continuous hF j).measurable.comp
    ((continuous_const.add continuous_id : Continuous (fun A : Matrix ι κ ℝ => X+A)).measurable.comp hd)
  refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact cube _ _

theorem average_lipschitz (hn : 0 < n) (hl : 0 ≤ L)
    {D : Ω → Matrix ι κ ℝ} (hd : Measurable D) {F : Matrix ι κ ℝ → κ → ℝ}
    (hF : LipschitzOutput n L F) (X Y : Matrix ι κ ℝ) :
    gap (average μ D n F X) (average μ D n F Y) ≤ L*normF (X-Y) := by
  let f ω := raw n F (X+D ω)-raw n F (Y+D ω)
  have he : average μ D n F X - average μ D n F Y = fun j => ∫ ω, f ω j ∂μ := by
    ext j
    exact (integral_sub (raw_integrable hd hF X j) (raw_integrable hd hF Y j)).symm
  rw [gap,he]
  apply average_bound (fun j => (raw_integrable hd hF X j).sub (raw_integrable hd hF Y j))
    (mul_nonneg hl (Real.sqrt_nonneg _))
  intro ω
  have hh := raw_lipschitz hn hF (X+D ω) (Y+D ω)
  rw [add_sub_add_right_eq_sub] at hh
  exact hh

end RegularCapacity.Obstruction
end
