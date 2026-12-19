import RegularCapacity.Gordon.Blocks
import RegularCapacity.Gaussian.Entries

/-!
# The matrix and both auxiliary vectors as standard Gaussian coordinate blocks
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Gordon

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Matrix
open scoped RealInnerProductSpace Real
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

open Gaussian
open Smoothing (normal)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem pi_law {X : ι → Ω → ℝ} (h : Standard μ X) :
    HasLaw (fun z i => X i z) (Measure.pi fun _ => normal) μ := by
  have hm := fun i => (h.law i).aemeasurable
  refine ⟨AEMeasurable.of_eval hm,?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map hm).mp h.indep]
  simp only [(h.law _).map_eq]

theorem coords (ι : Type*) [Fintype ι] :
    Standard (stdGaussian (EuclideanSpace ℝ ι)) (fun i z => z i) := by
  have h : HasLaw (fun z : EuclideanSpace ℝ ι => z.ofLp) (Measure.pi fun _ : ι => normal)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    have hm := (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ)).measurable
    refine ⟨hm.aemeasurable,?_⟩
    rw [← map_pi_eq_stdGaussian,Measure.map_map hm
      (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable]
    exact Measure.map_id
  have hl (i : ι) : HasLaw (fun z : EuclideanSpace ℝ ι => z i) normal
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    have hp := measurePreserving_eval (fun _ : ι => normal) i
    exact (show HasLaw (Function.eval i) normal (Measure.pi fun _ : ι => normal)
      from ⟨hp.measurable.aemeasurable,hp.map_eq⟩).comp h
  refine ⟨hl,(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hl i).aemeasurable)).mpr ?_⟩
  simp only [(hl _).map_eq]
  exact h.map_eq

theorem data_law : HasLaw (data (ι := ι) (κ := κ)) (Measure.pi fun _ => normal)
    (stdGaussian (Space ι κ)) :=
  pi_law ((coords (Index ι κ)).precomp (e := fun p => .inl (some p))
    (fun _ _ h => Option.some.inj (Sum.inl.inj h)))

def g (n : ℝ) (z : Space ι κ) := (√n)⁻¹ • first z
def h (n : ℝ) (z : Space ι κ) := (√n)⁻¹ • second z

theorem standard_g {n : ℝ} (hn : 0 < n) :
    Standard (stdGaussian (Space ι κ)) (fun i z => √n*g n z i) := by
  simp only [g,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hn).ne']
  exact (coords (Index ι κ)).precomp (e := fun i : ι => .inr (.inl i))
    (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))

theorem standard_h {n : ℝ} (hn : 0 < n) :
    Standard (stdGaussian (Space ι κ)) (fun j z => √n*h n z j) := by
  simp only [h,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hn).ne']
  exact (coords (Index ι κ)).precomp (e := fun j : κ => .inr (.inr j))
    (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))

end RegularCapacity.Gordon
end
