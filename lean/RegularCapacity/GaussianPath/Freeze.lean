import RegularCapacity.GaussianPath.Gain
import RegularCapacity.Step.Calculus

/-!
# Freezing the raw Jacobian on one physical interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable (j : Fin e.cols)

theorem frozen (hs : 0 ≤ s) (ht : s ≤ t) (hr : s < 1) :
    Frozen (law e) (info e s) (U e j s) (dW e s t) := by
  have hu (i) := slope_adapted e ⟨hs,hr.le⟩ j i
  exact ⟨info_le e s,hu,fun i => MemLp.of_bound
    ((hu i).mono (info_le e s)).aestronglyMeasurable e.L
      (.of_forall fun w => slope_bound e hr w j i),
    U_l2 e j hr,dW_l2 e hs ht,dW_zero e hs ht⟩

def approx (s t : ℝ) := pulse (U e j s) (dW e s t)
def err (s t : ℝ) := X e j t - X e j s - approx e j s t

theorem approx_known (hs : 0 ≤ s) (ht : s ≤ t) (hr : s < 1) :
    StronglyMeasurable[info e t] (approx e j s t) :=
  Finset.stronglyMeasurable_sum _ fun i _ =>
    (((frozen e j hs ht hr).known i).mono (info_mono e ht)).mul (dW_known e ht i).stronglyMeasurable

theorem cost_exact (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) :
    Step.second (law e) (err e j s t) =
      height e j t - height e j s - (t-s) * powerSum e j s := by
  have H := frozen e j hs ht hu
  have hp : Step.pair (law e) (approx e j s t) (X e j 1) = (t-s) * powerSum e j s :=
    H.response (d := t-s) (X_l2 e j 1) (partial_response e hs ht hr j)
  have hc : (law e)[X e j 1 | info e t] =ᵐ[law e] X e j t :=
    conditional e ⟨hs.trans ht,hr⟩ j
  have he := Step.transfer (info_le e t) (approx_known e j hs ht hu)
    ((X_l2 e j 1).integrable one_le_two) (H.mem.integrable_mul (X_l2 e j 1)) hc
  exact H.error (d := t-s) (dW_pair e hs ht) (X_l2 e j s) (X_l2 e j t)
    (adapted e s j).stronglyMeasurable (tower e ⟨hs,hu.le⟩ ⟨hs.trans ht,hr⟩ ht j)
    (he.symm.trans hp)

theorem cost_le (hs : 0 ≤ s) (ht : s ≤ t) (hr : t < 1) :
    Step.second (law e) (err e j s t) ≤ (t-s) * (powerSum e j t - powerSum e j s) := by
  rw [cost_exact e j hs ht hr.le (ht.trans_lt hr),mul_sub]
  exact sub_le_sub (gain e j hs ht hr) le_rfl

theorem err_l2 (hs : 0 ≤ s) (ht : s ≤ t) (hu : s < 1) :
    MemLp (err e j s t) 2 (law e) :=
  ((X_l2 e j t).sub (X_l2 e j s)).sub (frozen e j hs ht hu).mem

theorem err_known (hs : 0 ≤ s) (ht : s ≤ t) (hu : s < 1) :
    StronglyMeasurable[info e t] (err e j s t) :=
  ((adapted e t j).stronglyMeasurable.sub
    ((adapted e s j).stronglyMeasurable.mono (info_mono e ht))).sub (approx_known e j hs ht hu)

theorem err_zero (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) :
    (law e)[err e j s t | info e s] =ᵐ[law e] 0 := by
  have H := frozen e j hs ht hu
  have h₁ := (X_l2 e j s).integrable one_le_two
  have h₂ := (X_l2 e j t).integrable one_le_two
  have h₃ : StronglyMeasurable[info e s] (X e j s) := (adapted e s j).stronglyMeasurable
  have he : (law e)[X e j t | info e s] =ᵐ[law e] X e j s :=
    tower e ⟨hs,hu.le⟩ ⟨hs.trans ht,hr⟩ ht j
  refine (condExp_sub (h₂.sub h₁) (H.mem.integrable one_le_two) _).trans ?_
  filter_upwards [condExp_sub h₂ h₁ (info e s),he,H.center] with w hw h h'
  simp only [Pi.sub_apply,hw,h,h',condExp_of_stronglyMeasurable (info_le e s) h₃ h₁,
    Pi.zero_apply,sub_self]

end RegularCapacity.GaussianPath
end
