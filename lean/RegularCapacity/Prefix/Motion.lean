import RegularCapacity.Prefix.State

/-!
# Weak heat equation and diffusion coefficient before the terminal time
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

def active (s : ℝ) := if s ∈ Ico (0:ℝ) 1 then s else 0

theorem active_mem (s : ℝ) : active s ∈ Ico (0:ℝ) 1 := by
  unfold active
  split
  · assumption
  exact ⟨le_rfl,zero_lt_one⟩

theorem active_meas : Measurable active := Measurable.ite measurableSet_Ico measurable_id measurable_const

def raw (h : Data a Q f U) : Columns.Path where
  state := state h
  rate s := Flow.tilted origin (signal h) (active_mem s)
  continuous _ hp := state_cont h hp
  measurable _ hp := by
    simp only [Flow.tilted_formula _ _ _ hp]
    have hm := (Flow.speed_meas origin (signal h)).comp active_meas
    exact Measurable.ite (measurableSet_eq_fun hm measurable_const)
      measurable_const (((Flow.flux_meas origin (signal h) hp).comp active_meas).div hm)

def speed (h : Data a Q f U) := Flow.speed origin (signal h)

theorem speed_nonneg (s : ℝ) : 0 ≤ speed h s := Flow.speed_nonneg _ _ _

theorem start_zero : origin.moment = 0 := by
  rw [Law.moment,Positive.origin_eval]
  norm_num

theorem current (hs : s < 1) :
    Flow.current (signal h) s = profile f s ∘ Prod.snd := by
  funext z
  rw [Flow.current,Flow.position,Heat.normal_eq ((signal h).payoff _).meas (sub_pos.2 hs)]
  rfl

theorem raw_eval (hp : Continuous p) (hs : s < 1) :
    ((raw h).state s).eval p = Flow.eval origin (signal h) p s := by
  rw [Flow.eval,current h hs]
  refine (state_eval h hp s).trans ?_
  exact (Polarization.pull (measurePreserving_snd (μ := origin.μ) (ν := normal))
    (hp.measurable.comp (profile_meas h s)).aestronglyMeasurable).symm

theorem raw_derivative (T : Test) (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun t => ((raw h).state t).eval T.f)
      (speed h s * ((raw h).rate s).eval T.dd / 2) s := by
  have he : speed h s * ((raw h).rate s).eval T.dd = Flow.flux origin (signal h) T.dd s := by
    have hx : active s = s := ite_eq_left ⟨hs.1.le,hs.2⟩
    simpa only [raw,speed,hx] using
      Flow.tilted_eval origin (signal h) (active_mem s) T.continuous
  rw [he]
  exact (Flow.derivative origin (signal h) hs T).congr_of_eventuallyEq
    ((gt_mem_nhds hs.2).mono fun _ ht => raw_eval h T.cont ht)

theorem clock_derivative (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (clock f) (speed h s) s := by
  have he (x : ℝ) : ((raw h).state x).eval Test.square.f = clock f x := state_moment h x
  simpa only [he,show Test.square.dd = fun _ => 2 from rfl,Law.const,
    mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)] using raw_derivative h Test.square hs

end RegularCapacity.Prefix
end
