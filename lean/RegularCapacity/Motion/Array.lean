import RegularCapacity.Motion.Repeat
import RegularCapacity.Motion.Scalar
import RegularCapacity.Spectral.Brownian

/-!
# Matrix Brownian motion on a finite product of continuous modifications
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

def pack (n : ℝ) (u : ι × κ → ℝ) := Matrix.of fun i j => (√n)⁻¹ * u (i,j)

theorem pack_cont (n : ℝ) : Continuous (pack (ι := ι) (κ := κ) n) :=
  continuous_matrix fun i j => continuous_const.mul (continuous_apply (i,j))

def Y (n t : ℝ) (z : ι × κ → Ω) := pack n (collect (ι × κ) (X H t) z)

theorem Y_meas [Fintype ι] [Fintype κ] (t : ℝ) : Measurable (Y (ι := ι) (κ := κ) H n t) :=
  (pack_cont n).measurable.comp (measurable_collect _ (measurable H t))

theorem Y_cont (z : ι × κ → Ω) : Continuous (fun t => Y H n t z) :=
  (pack_cont n).comp (continuous_pi fun p => cont H (z p))

theorem Y_diff (a b : ℝ) :
    increment (Y (ι := ι) (κ := κ) H n) a b =
      pack n ∘ collect (ι × κ) (fun z => X H b z - X H a z) := by
  ext z i j
  simp [increment,Y,pack,collect,mul_sub]

variable [Fintype ι] [Fintype κ] [IsProbabilityMeasure μ]

theorem Y_symmetric (ha : 0 ≤ a) (hab : a ≤ b) :
    IdentDistrib (increment (Y H n) a b) (fun z => -increment (Y H n) a b z)
      (copies (ι × κ) μ) (copies _ μ) := by
  have hm : Measurable (fun z => X H b z - X H a z) := (measurable H b).sub (measurable H a)
  have hh := (collect_ident (ι × κ) hm hm.neg (symmetric H ha hab)).comp (pack_cont n).measurable
  rw [Y_diff]
  convert hh using 1
  ext z i j
  simp [pack,collect]
  ring

theorem Y_law (ha : 0 ≤ a) (hab : a ≤ b) :
    IdentDistrib (increment (Y H n) a b) (fun z => √(b-a) • normalized (Y H n) 1 z)
      (copies (ι × κ) μ) (copies _ μ) := by
  have hm : Measurable (fun z => X H b z - X H a z) := (measurable H b).sub (measurable H a)
  have hh := (collect_ident (ι × κ) hm (measurable_const.mul (measurable H 1))
    (scale_law H ha hab)).comp (pack_cont n).measurable
  rw [Y_diff]
  convert hh using 1
  ext z i j
  simp [normalized,Y,pack,collect,mul_left_comm]

theorem Y_history (ht : t ≤ b) (s : Finset ℝ) (hs : ∀ u ∈ s, u ≤ t) :
    IndepFun (fun z (u : s) => Y H n u z) (increment (Y H n) t b)
      (copies (ι × κ) μ) := by
  let f := fun (v : ι × κ → s → ℝ) (u : s) => pack n (fun p => v p u)
  have hf : Measurable f := Measurable.of_eval fun u =>
    (pack_cont n).measurable.comp (Measurable.of_eval fun p =>
      (measurable_pi_apply u).comp (measurable_pi_apply p))
  rw [Y_diff]
  exact (collect_indep (ι × κ) (Measurable.of_eval (fun u : s => measurable H u))
    ((measurable H b).sub (measurable H t)) (history H ht s hs)).comp hf (pack_cont n).measurable

theorem motion (n : ℝ) : BrownianInputs (copies (ι × κ) μ) (Y H n) := by
  refine ⟨Eventually.of_forall (fun z => (Y_cont H z).continuousOn),?_,
    fun _ _ ha hab _ => Y_law H ha hab⟩
  intro b hb
  exact ⟨fun t _ => Y_meas H t,fun t ht => Y_symmetric H ht.1 ht.2,
    fun t ht s hs => Y_history H ht.2 s (fun u hu => (hs u hu).2)⟩

end RegularCapacity.Motion
end
