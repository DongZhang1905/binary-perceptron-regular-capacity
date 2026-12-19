import RegularCapacity.Motion.Array
import RegularCapacity.Gordon.Laws

/-!
# Normalized Brownian marginals and realization of any Gaussian design at time one
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Motion

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral
open scoped Real
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
  {a b t : ℝ}
open Matrix
variable {ι κ : Type*} {n : ℝ}

open Gaussian
open Smoothing (normal)
variable [Fintype ι] [Fintype κ] [IsProbabilityMeasure μ]

theorem entries (hn : 0 < n) (ht : 0 < t) :
    Entries (copies (ι × κ) μ) (normalized (Y H n) t) n := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (continuous_const_smul _).measurable.comp (Y_meas H t)
  · exact iIndepFun_pi (μ := fun _ : ι × κ => μ)
      (X := fun _ z => (√t)⁻¹ * ((√n)⁻¹ * X H t z))
      (fun _ => (measurable_const.mul (measurable_const.mul (measurable H t))).aemeasurable)
  intro i j
  have he := (standard H ht).comp (measurePreserving_eval (fun _ : ι × κ => μ) (i,j)).hasLaw
  apply he.congr
  exact Eventually.of_forall fun z => by
    change √n * ((√t)⁻¹ * ((√n)⁻¹ * X H t (z (i,j)))) = _
    rw [mul_left_comm,mul_inv_cancel_left₀ (Real.sqrt_pos.2 hn).ne']
    rfl

theorem endpoint_entries (hn : 0 < n) : Entries (copies (ι × κ) μ) (Y H n 1) n := by
  have he : normalized (Y (ι := ι) (κ := κ) H n) 1 = Y H n 1 := by
    funext z
    simp [normalized]
  exact he ▸ entries (ι := ι) (κ := κ) H hn zero_lt_one

omit H in
theorem design_law {A : Ω → Matrix ι κ ℝ} (hn : 0 < n) (ha : Entries μ A n) :
    HasLaw A ((Measure.pi (fun _ : ι × κ => normal)).map (pack n)) μ := by
  have hc : HasLaw (pack n) ((Measure.pi (fun _ : ι × κ => normal)).map (pack n))
      (Measure.pi (fun _ : ι × κ => normal)) := ⟨(pack_cont _).measurable.aemeasurable,rfl⟩
  apply (hc.comp (Gordon.pi_law ha.standard)).congr
  refine Eventually.of_forall fun z => ?_
  ext i j
  simp only [Function.comp_apply,pack,of_apply,inv_mul_cancel_left₀ (Real.sqrt_pos.2 hn).ne']

theorem endpoint_law {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {A : Ω' → Matrix ι κ ℝ} (hn : 0 < n) (ha : Entries ν A n) :
    IdentDistrib A (Y H n 1) ν (copies (ι × κ) μ) :=
  (design_law hn ha).identDistrib (design_law hn (endpoint_entries H hn))

end RegularCapacity.Motion
end
