import RegularCapacity.Flow.Tilt
import RegularCapacity.Flow.Integral

/-!
# The conditional state weighted by squared spatial derivative
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Flow

open MeasureTheory Filter Topology Set
open ProbabilityTheory Heat Columns
open Smoothing (normal)
open scoped Real
variable {t s x y g d : ℝ}
variable {M : Law} {p : ℝ → ℝ}

def speed (M : Law) (F : Signal) := flux M F (fun _ => 1)

theorem speed_eq (M : Law) (F : Signal) (t : ℝ) :
    speed M F t = ∫ z, scale F t z ^ 2 ∂base M := by
  simp only [speed,flux,one_mul]

theorem speed_nonneg (M : Law) (F : Signal) (t : ℝ) : 0 ≤ speed M F t := by
  rw [speed_eq]
  exact integral_nonneg fun z => sq_nonneg _

theorem speed_meas (M : Law) (F : Signal) : Measurable (speed M F) :=
  flux_meas M F continuous_const

theorem tilt (M : Law) (F : Signal) (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ N : Law, ∀ p, Continuous p → speed M F t * N.eval p = flux M F p t := by
  have hi : Integrable (fun z => scale F t z^2) (base M) := by
    simpa only [one_mul] using scaled_int M F (p := fun _ => 1) continuous_const ht
  rw [speed_eq]
  exact weight_exists (state_meas F t) (Eventually.of_forall (F.unit ht.2))
    ((scale_meas F t).pow_const 2) hi (Eventually.of_forall fun z => sq_nonneg _)

def tilted (M : Law) (F : Signal) (ht : t ∈ Ico (0:ℝ) 1) : Law :=
  if speed M F t = 0 then M else (tilt M F ht).choose

theorem tilted_eval (M : Law) (F : Signal) (ht : t ∈ Ico (0:ℝ) 1) (hp : Continuous p) :
    speed M F t * (tilted M F ht).eval p = flux M F p t := by
  rw [← (tilt M F ht).choose_spec p hp,tilted]
  split
  · rename_i h; simp only [h,zero_mul]
  rfl

theorem tilted_formula (M : Law) (F : Signal) (ht : t ∈ Ico (0:ℝ) 1) (hp : Continuous p) :
    (tilted M F ht).eval p =
      if speed M F t = 0 then M.eval p else flux M F p t / speed M F t := by
  split
  · rename_i h; simp only [tilted,h,ite_true]
  rename_i h
  rw [eq_div_iff h,mul_comm,tilted_eval M F ht hp]

end RegularCapacity.Flow
end
