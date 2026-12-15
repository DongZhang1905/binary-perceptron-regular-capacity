import RegularCapacity.Positive.Weights

/-!
# A quadratic column path with linear rates

The state is the quadratic Bézier interpolation of the point mass,
a mixture of uniform and balanced signs, and the balanced signs.
Two rate identities follow by integration by parts.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Positive

open MeasureTheory Set Filter Topology
open Columns
open Endpoint

theorem clip_continuous (l r : ℝ) : Continuous (clip l r) := by unfold clip; fun_prop

theorem clip_matches {l r x : ℝ} (h : x ∈ Icc l r) : clip l r x = x := by
  rw [clip,min_eq_right h.2,max_eq_right h.1]

theorem final_flux (T : Test) :
    final_weight.law.eval T.dd = 4*(signs.eval T.f-middle.eval T.f) := by
  rw [Weight.eval,parabola_id,middle_eval T.cont,uniform_eval,signs_eval T.cont]
  ring

theorem early_flux (T : Test) :
    early_weight.law.eval T.dd = 4*(middle.eval T.f-origin.eval T.f) := by
  rw [Weight.eval,middle_eval T.cont,uniform_eval,signs_eval T.cont,origin_eval]
  have h₁ : IntervalIntegrable (fun x => 2*(tent x*T.dd x)) volume (-1) 1 :=
    ((cont_tent.mul T.continuous).intervalIntegrable _ _).const_mul _
  have h₂ : IntervalIntegrable (fun x => parabola x*T.dd x) volume (-1) 1 :=
    (cont_parabola.mul T.continuous).intervalIntegrable _ _
  simp only [early,sub_mul,mul_assoc]
  rw [intervalIntegral.integral_sub h₁ h₂,intervalIntegral.integral_const_mul,
    tent_id,parabola_id]
  ring

def state (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Law :=
  mix (mix origin middle t ht) (mix middle signs t ht) t ht

def rate (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Law :=
  mix early_weight.law final_weight.law t ht

theorem state_eval {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f) :
    (state t ht).eval f = (1-t)^2*origin.eval f+2*t*(1-t)*middle.eval f+t^2*signs.eval f := by
  simp only [state,mix_eval _ _ _ hf]
  ring

theorem rate_eval {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f) :
    (rate t ht).eval f = (1-t)*early_weight.law.eval f+t*final_weight.law.eval f :=
  mix_eval _ _ _ hf

def examplePath : Path where
  state s := state (clip 0 1 s) (clip_range zero_le_one s)
  rate s := rate (clip 0 1 s) (clip_range zero_le_one s)
  continuous f hf := by
    simp only [state_eval _ hf]
    have hc := clip_continuous 0 1
    fun_prop
  measurable f hf := by
    simp only [rate_eval _ hf]
    have hc := clip_continuous 0 1
    exact Continuous.measurable (by fun_prop)

theorem at_time {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    examplePath.state t = state t ht ∧ examplePath.rate t = rate t ht := by
  simp [examplePath,clip_matches ht]

theorem example_start (T : Test) : (examplePath.state 0).eval T.f = T.f 0 := by
  rw [(at_time ⟨le_rfl,zero_le_one⟩).1,state_eval _ T.cont,origin_eval]
  ring
end RegularCapacity.Positive
end
