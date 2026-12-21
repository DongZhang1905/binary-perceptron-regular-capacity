import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import RegularCapacity.Step.Orthogonal

/-!
# Fourth moments of a real Gaussian variable
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y Z : Ω → ℝ} {d : ℝ}

theorem four_two : ENNReal.HolderTriple 4 4 2 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

theorem mul_four (h : MemLp X 4 μ) (k : MemLp Y 4 μ) : MemLp (X * Y) 2 μ :=
  letI := four_two
  h.mul k

theorem sq_four (h : MemLp X 4 μ) : MemLp (fun w => X w ^ 2) 2 μ := by
  simpa only [Pi.mul_def,sq] using mul_four h h

def normalFourth : ℝ := ∫ x, x^4 ∂gaussianReal 0 1

theorem normalFourth_nonneg : 0 ≤ normalFourth :=
  integral_nonneg fun _ => by positivity

theorem normal_fourth (hd : 0 ≤ d) (h : HasLaw X (gaussianReal 0 d.toNNReal) μ) :
    (∫ w, X w ^ 4 ∂μ) = d^2 * normalFourth := by
  have hz : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  have hr := gaussianReal_const_mul hz (Real.sqrt d)
  rw [mul_zero,mul_one] at hr
  have he : NNReal.mk (Real.sqrt d ^ 2) (sq_nonneg _) = d.toNNReal :=
    NNReal.eq ((Real.sq_sqrt hd).trans (Real.coe_toNNReal _ hd).symm)
  rw [he] at hr
  have hf : Measurable (fun x : ℝ => x^4) := measurable_id.pow_const _
  refine (h.integral_comp hf.aestronglyMeasurable).trans ?_
  rw [← hr.integral_comp hf.aestronglyMeasurable]
  simp only [Function.comp_def,id_eq,mul_pow,integral_const_mul,normalFourth]
  rw [show Real.sqrt d ^ 4 = d^2 by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt hd]]

end RegularCapacity.Step
end

/-!
# Conditional orthogonality for elementary projections
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} {m l : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem times_zero (hx : StronglyMeasurable[m] X) (hy : Integrable Y μ)
    (hi : Integrable (X * Y) μ) (he : μ[Y | m] =ᵐ[μ] 0) :
    μ[X * Y | m] =ᵐ[μ] 0 := by
  refine (condExp_mul_of_stronglyMeasurable_left hx hi hy).trans ?_
  filter_upwards [he] with w hw
  simp [hw]

omit [IsProbabilityMeasure μ] in
theorem minus_zero (hx : Integrable X μ) (hy : Integrable Y μ)
    (he : μ[X | m] =ᵐ[μ] Z) (hg : μ[Y | m] =ᵐ[μ] Z) :
    μ[X-Y | m] =ᵐ[μ] 0 := by
  refine (condExp_sub hx hy m).trans ?_
  filter_upwards [he,hg] with w hw hv
  simp [hw,hv]

theorem past_factor (hm : m ≤ l) (hl : l ≤ m₀)
    (hx : StronglyMeasurable[l] X) (hy : Integrable Y μ)
    (hi : Integrable (X * Y) μ) (he : μ[Y | l] =ᵐ[μ] Z) :
    μ[X * Z | m] =ᵐ[μ] μ[X * Y | m] := by
  refine EventuallyEq.trans ?_ (condExp_condExp_of_le hm hl)
  apply condExp_congr_ae
  exact ((condExp_mul_of_stronglyMeasurable_left hx hi hy).trans
    (EventuallyEq.rfl.mul he)).symm

omit [IsProbabilityMeasure μ] in
theorem squares (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (h : μ[X * Y | m] =ᵐ[μ] 0) :
    μ[(X+Y) * (X+Y) | m] =ᵐ[μ] μ[X*X | m] + μ[Y*Y | m] := by
  rw [mul_add,add_mul,add_mul,mul_comm Y X]
  have hi := hx.integrable_mul hy
  refine (condExp_add ((hx.integrable_mul hx).add hi) (hi.add (hy.integrable_mul hy)) m).trans ?_
  filter_upwards [condExp_add (hx.integrable_mul hx) hi m,
    condExp_add hi (hy.integrable_mul hy) m,h] with w hw hv he
  simp only [Pi.add_apply,hw,hv,he,Pi.zero_apply,zero_add,add_zero]

theorem variance_bound (hm : m ≤ m₀) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (hz : MemLp Z 2 μ) (ht : StronglyMeasurable[m] X)
    (he : μ[Y | m] =ᵐ[μ] X) (hr : μ[Z * (Y-X-Z) | m] =ᵐ[μ] 0) :
    μ[(Y-X-Z)*(Y-X-Z) | m] ≤ᵐ[μ] μ[Y*Y | m] - X*X := by
  have hi := hy.sub hx
  have hn := minus_zero (m := m) (hy.integrable one_le_two)
    (hx.integrable one_le_two) he
    (EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm ht (hx.integrable one_le_two)))
  have hv := squares hx hi (times_zero ht (hi.integrable one_le_two) (hx.integrable_mul hi) hn)
  have hw := squares hz (hi.sub hz) hr
  rw [add_sub_cancel,condExp_of_stronglyMeasurable hm (ht.mul ht) (hx.integrable_mul hx)] at hv
  rw [add_sub_cancel] at hw
  have hp : 0 ≤ᵐ[μ] μ[Z*Z | m] := condExp_nonneg (.of_forall fun _ => mul_self_nonneg _)
  filter_upwards [hv,hw,hp] with w h₁ h₂ h₃
  simp only [Pi.zero_apply,Pi.add_apply,Pi.sub_apply] at *
  linarith

end RegularCapacity.Step
end

/-!
# The frozen stochastic sum is a conditional projection
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z : Ω → ℝ}
variable {ι : Type*} [Fintype ι] {A W : ι → Ω → ℝ} {d : ℝ}

theorem Frozen.residual [DecidableEq ι] (H : Frozen μ m A W)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (ht : StronglyMeasurable[m] X)
    (hc : ∀ i j, μ[W i * W j | m] =ᵐ[μ] fun _ => if i = j then d else 0)
    (hr : ∀ i, μ[W i * Y | m] =ᵐ[μ] d • A i)
    (i : ι) :
    μ[W i * (Y-X-pulse A W) | m] =ᵐ[μ] 0 := by
  rw [mul_sub,mul_sub]
  have hz : μ[W i * X | m] =ᵐ[μ] 0 := by
    rw [mul_comm]
    exact times_zero ht ((H.noise i).integrable one_le_two) (hx.integrable_mul (H.noise i))
      (H.zero i)
  have hi := (H.noise i).integrable_mul hy
  have hg := (H.noise i).integrable_mul hx
  refine minus_zero (hi.sub hg) ((H.noise i).integrable_mul H.mem) ?_ (H.diagonal hc i)
  refine (condExp_sub hi hg m).trans ?_
  filter_upwards [hr i,hz] with w hw hg
  simp [hw,hg]

theorem Frozen.projection [DecidableEq ι] (H : Frozen μ m A W)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (ht : StronglyMeasurable[m] X)
    (hc : ∀ i j, μ[W i * W j | m] =ᵐ[μ] fun _ => if i = j then d else 0)
    (hr : ∀ i, μ[W i * Y | m] =ᵐ[μ] d • A i) (he : μ[Y | m] =ᵐ[μ] X) :
    μ[(Y-X-pulse A W)*(Y-X-pulse A W) | m] ≤ᵐ[μ] μ[Y*Y | m] - X*X := by
  apply variance_bound H.le hx hy H.mem ht he
  let D := Y-X-pulse A W
  have hd := (hy.sub hx).sub H.mem
  have hi (i : ι) (_ : i ∈ Finset.univ) : Integrable (A i * W i * D) μ :=
    (H.term i).integrable_mul hd
  have hv (i : ι) : μ[A i * W i * D | m] =ᵐ[μ] 0 := by
    have hu := hi i (Finset.mem_univ _)
    rw [mul_assoc] at hu ⊢
    exact times_zero (H.known i) ((H.noise i).integrable_mul hd) hu
      (H.residual hx hy ht hc hr i)
  change μ[(∑ i, A i * W i) * D | m] =ᵐ[μ] _
  rw [Finset.sum_mul]
  refine (condExp_finsetSum hi m).trans ?_
  filter_upwards [ae_all_iff.mpr hv] with w hw
  simp [Finset.sum_apply,hw]

end RegularCapacity.Step
end

/-!
# Control of a stochastic error with an unbounded predictable weight
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} {m l : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z : Ω → ℝ}

theorem fourth_weight {c : ℝ} (hm : m ≤ m₀)
    (hx : StronglyMeasurable[m] X) (h₄ : MemLp (fun w => X w ^ 4) 2 μ)
    (hy : MemLp Y 4 μ) (hv : μ[Y*Y | m] ≤ᵐ[μ] fun _ => c) :
    (∫ w, X w ^ 4 * (Y w)^2 ∂μ) ≤ c * ∫ w, X w^4 ∂μ := by
  let H := fun w => X w ^ 4
  have ht : StronglyMeasurable[m] H := hx.pow 4
  have hp := mul_four hy hy
  have hi : Integrable (H * (Y*Y)) μ := h₄.integrable_mul hp
  have he := condExp_mul_of_stronglyMeasurable_left ht hi (hp.integrable one_le_two)
  have eq : (fun w => X w ^ 4 * (Y w)^2) = H * (Y*Y) := by ext w; simp [H,pow_two]
  rw [eq,← integral_condExp hm (f := H * (Y*Y)),← integral_const_mul]
  refine integral_mono_ae integrable_condExp ((h₄.integrable one_le_two).const_mul _) ?_
  filter_upwards [he,hv] with w hw h
  rw [hw,Pi.mul_apply,mul_comm]
  exact mul_le_mul_of_nonneg_right h (show 0 ≤ X w^4 by positivity)

theorem weighted {c r : ℝ} (hm : m ≤ m₀)
    (hx : StronglyMeasurable[m] X) (h : MemLp X 4 μ) (h₄ : MemLp (fun w => X w ^ 4) 2 μ)
    (hy : MemLp Y 4 μ) (hv : μ[Y*Y | m] ≤ᵐ[μ] fun _ => c) :
    2 * r * second μ (X * Y) ≤ r^2 * (c * ∫ w, X w^4 ∂μ) + second μ Y := by
  have hz := mul_four h hy
  have hw := fourth_weight hm hx h₄ hy hv
  have hi := (h₄.integrable_mul (sq_four hy)).const_mul (r^2)
  simp only [Pi.mul_apply] at hi
  have hh := hy.mono_exponent (show (2:ENNReal) ≤ 4 by norm_num)
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left hw (sq_nonneg r)) _)
  unfold second
  rw [← integral_const_mul,← integral_const_mul,← integral_add hi hh.integrable_sq]
  refine integral_mono ((hz.integrable_sq).const_mul _) (hi.add hh.integrable_sq) ?_
  intro w
  simp only [Pi.mul_apply]
  nlinarith only [sq_nonneg ((r * X w ^ 2 - 1) * Y w)]

end RegularCapacity.Step
end
