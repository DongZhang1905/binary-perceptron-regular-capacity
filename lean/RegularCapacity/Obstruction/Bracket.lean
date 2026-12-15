import RegularCapacity.Obstruction.Derivative
import RegularCapacity.Obstruction.Experiment
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The terminal bracket as a supremum of integrated quadratic forms
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Obstruction

open Matrix MeasureTheory Filter Topology
open Spectral

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {m n L : ℝ} {A B : Matrix ι κ ℝ} {x y : κ → ℝ}
open Set

def actionIntegral (V : ℝ → Matrix κ (ι × κ) ℝ) (x : κ → ℝ) :=
  ∫ s in Ioo (0:ℝ) 1, energy ((V s)ᵀ *ᵥ x)

def bracket (V : ℝ → Matrix κ (ι × κ) ℝ) :=
  sSup (range (fun x => actionIntegral V x / energy x))

def Controlled (V : ℝ → Matrix κ (ι × κ) ℝ) (L : ℝ) :=
  (∀ x, AEStronglyMeasurable (fun s => energy ((V s)ᵀ *ᵥ x))
    (volume.restrict (Ioo (0:ℝ) 1))) ∧
  ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 1), Bound (V s)ᵀ (L^2)

variable {V : ℝ → Matrix κ (ι × κ) ℝ}

theorem action_integrable (h : Controlled V L) (x : κ → ℝ) :
    IntegrableOn (fun s => energy ((V s)ᵀ *ᵥ x)) (Ioo (0:ℝ) 1) := by
  refine (integrable_const (L^2*energy x)).mono' (h.1 x) ?_
  filter_upwards [h.2] with s hs
  rw [Real.norm_eq_abs,abs_of_nonneg (energy_nonneg _)]
  exact hs x

theorem action_le (h : Controlled V L) (x : κ → ℝ) : actionIntegral V x ≤ L^2*energy x := by
  have hi := integral_mono_ae (action_integrable h x) (integrable_const (L^2*energy x))
    (h.2.mono fun _ hs => hs x)
  rw [setIntegral_const,Real.volume_real_Ioo] at hi
  simpa [actionIntegral] using hi

theorem bracket_le (h : Controlled V L) : bracket V ≤ L^2 := by
  apply Real.sSup_le _ (sq_nonneg _)
  rintro _ ⟨x,rfl⟩
  rcases (energy_nonneg x).eq_or_lt with he | hp
  · change actionIntegral V x / energy x ≤ L^2
    rw [← he,div_zero]
    exact sq_nonneg _
  · exact (div_le_iff₀ hp).2 (action_le h x)

theorem bracket_nonneg (V : ℝ → Matrix κ (ι × κ) ℝ) : 0 ≤ bracket V := by
  apply Real.sSup_nonneg
  rintro _ ⟨x,rfl⟩
  exact div_nonneg (integral_nonneg fun _ => energy_nonneg _) (energy_nonneg x)

theorem scaled_bracket (hn : 0 < n) (h : Controlled V L) :
    |bracket V/n| ≤ (L/√n)^2 := by
  rw [abs_of_nonneg (div_nonneg (bracket_nonneg V) hn.le),div_pow,Real.sq_sqrt hn.le]
  exact div_le_div_of_nonneg_right (bracket_le h) hn.le

/-- No differentiability at the terminal time is required. -/
theorem controlled_of_average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hn : 0 < n) (hl : 0 ≤ L)
    {F : Matrix ι κ ℝ → κ → ℝ} (hF : LipschitzOutput n L F)
    (hm : ∀ x, AEStronglyMeasurable (fun s => energy ((V s)ᵀ *ᵥ x))
      (volume.restrict (Ioo (0:ℝ) 1)))
    {D : ℝ → Ω → Matrix ι κ ℝ} {X : ℝ → Matrix ι κ ℝ}
    (hj : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 1),
      Measurable (D s) ∧ JacobianAt (average μ (D s) n F) (X s) (V s)) :
    Controlled V L :=
  ⟨hm,hj.mono fun _ h => jacobian_bound hn hl h.1 hF h.2⟩

end RegularCapacity.Obstruction
end
