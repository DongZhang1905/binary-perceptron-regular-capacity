import RegularCapacity.Flow.Schwarz
import RegularCapacity.Flow.Path

/-!
# An affinity lower bound before the stopping time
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

theorem scale_int (M : Law) (F : Signal) (ht : t ∈ Ico (0:ℝ) 1) :
    Integrable (scale F t) (base M) :=
  integ (scale_meas F t) (F.dx (sub_pos.mpr ht.2) ⟨ht.1,by linarith⟩)

theorem amp (M : Law) (F : Signal) (hs : s ∈ Ico (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) s) :
    |∫ z, scale F t z ∂base M| ≤ Retiming.amplitude (path M F hs) (speed M F) t := by
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1,ht.2.trans_lt hs.2⟩
  apply glb_scaled (speed_nonneg M F t)
  rintro p ⟨hc,c,hc',C,hb⟩
  have hp (z) := hc'.trans_le (hb z).1
  have hi : Continuous (fun z => (p z)⁻¹) := hc.inv₀ fun z => (hp z).ne'
  have he : Integrable (fun z => p (current F t z)) (base M) := by
    refine integ (hc.measurable.comp (state_meas F t)) (C := C) ?_
    intro z
    simp only [Real.norm_eq_abs,abs_of_pos (hp _)]
    exact (hb _).2
  have hpos : 0 < ∫ z, p (current F t z) ∂base M := by
    refine hc'.trans_le ?_
    simpa using integral_mono (integrable_const (μ := base M) c) he (fun z => (hb _).1)
  have hr : ∀ P Q : Law, trial P.μ Q.μ p = P.eval p * Q.eval (fun x => (p x)⁻¹) :=
    fun _ _ => rfl
  rw [hr,path_eval M F hs ht hc,mul_left_comm,path_flux M F hs ht hi]
  exact weighted_mean he (scale_int M F ht') (scaled_int M F hi ht') (fun _ => hp _) hpos

end RegularCapacity.Flow
end
