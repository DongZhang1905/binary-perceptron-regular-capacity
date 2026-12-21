import RegularCapacity.Prefix.Motion

/-!
# The covariance controls both the diffusion speed and the affinity
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Prefix

open MeasureTheory Filter Topology Set
open Smoothing Start Split Columns
open scoped Real
variable {a b Q s t v : ℝ} {f U p : ℝ → ℝ}
variable (h : Data a Q f U)
open RegularCapacity.Positive (origin)

theorem agrees (hs : s ∈ Ico (0:ℝ) 1) :
    (raw h).h s = (Flow.path origin (signal h) hs).h s := by
  have hx : active s = s := ite_eq_left hs
  have hx' : Flow.stop s s = s := Flow.stop_eq ⟨hs.1,le_rfl⟩
  have he : (Flow.base origin).map (Flow.current (signal h) s) = normal.map (profile f s) := by
    rw [current h hs.2,← Measure.map_map (profile_meas h s) measurable_snd]
    exact congrArg (Measure.map (profile f s)) (measurePreserving_snd (μ := origin.μ)).map_eq
  simp only [Columns.Path.h,raw,state,Flow.path,Flow.maps,hx,hx',he]

theorem floor (hs : s ∈ Ico (0:ℝ) 1) :
    covariance f ^ 2 ≤ speed h s * (raw h).h s ^ 2 := by
  have hc : covariance f = Flow.score origin (signal h) := Start.evaluate start_zero (signal h)
  have he := Flow.lower origin (signal h) hs (right_mem_Icc.2 hs.1)
  rw [← hc,Retiming.amplitude,← agrees h hs] at he
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (Flow.speed_nonneg _ _ _)] at hh
  exact hh

theorem speed_pos (ha : 0 < a) (hs : s ∈ Ico (0:ℝ) 1) : 0 < speed h s :=
  pos_of_mul_pos_left ((h.positive ha).trans_le (floor h hs)) (sq_nonneg _)

include h in
theorem clock_cont : Continuous (clock f) := by
  have he : clock f = fun s => (state h s).eval (fun x => x^2) :=
    funext fun s => (state_moment h s).symm
  rw [he]
  exact state_cont h (by fun_prop)

include h in
theorem clock_zero : clock f 0 = 0 := by
  change energy (profile f 0) = 0
  rw [profile_zero h]
  simp [energy]

include h in
theorem clock_one : clock f 1 = Q := by
  change energy (profile f 1) = Q
  rw [profile_one,h.variance]

include h in
theorem clock_strict (ha : 0 < a) : StrictMonoOn (clock f) (Icc (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (clock_cont h).continuousOn
  rw [interior_Icc]
  intro x hx
  rw [(clock_derivative h hx).deriv]
  exact speed_pos h ha ⟨hx.1.le,hx.2⟩

end RegularCapacity.Prefix
end
