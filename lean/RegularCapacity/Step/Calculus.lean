import Mathlib.Probability.Moments.Variance
import RegularCapacity.Bridge.Product
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Second moments and conditioning for finite stochastic sums
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m l : MeasurableSpace Ω} {X Y Z : Ω → ℝ}

def second (μ : Measure Ω) (X : Ω → ℝ) := ∫ w, X w ^ 2 ∂μ
def pair (μ : Measure Ω) (X Y : Ω → ℝ) := ∫ w, (X*Y) w ∂μ

omit [IsProbabilityMeasure μ] in
theorem swap (X Y : Ω → ℝ) : pair μ X Y = pair μ Y X := by rw [pair,mul_comm,pair]

omit [IsProbabilityMeasure μ] in
theorem self (X : Ω → ℝ) : pair μ X X = second μ X := by simp [pair,second,sq]

omit [IsProbabilityMeasure μ] in
theorem add (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hz : MemLp Z 2 μ) :
    pair μ X (Y+Z) = pair μ X Y + pair μ X Z := by
  rw [pair,mul_add,integral_add' (hx.integrable_mul hy) (hx.integrable_mul hz)]
  rfl

omit [IsProbabilityMeasure μ] in
theorem sub (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (hz : MemLp Z 2 μ) :
    pair μ X (Y-Z) = pair μ X Y - pair μ X Z := by
  rw [pair,mul_sub,integral_sub' (hx.integrable_mul hy) (hx.integrable_mul hz)]
  rfl

omit [IsProbabilityMeasure μ] in
theorem plus (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    second μ (X+Y) = second μ X + 2 * pair μ X Y + second μ Y := by
  rw [← self,add (hx.add hy) hx hy,swap (X+Y) X,swap (X+Y) Y,
    add hx hx hy,add hy hx hy,swap Y X,self,self]
  ring

omit [IsProbabilityMeasure μ] in
theorem minus (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    second μ (X-Y) = second μ X - 2 * pair μ X Y + second μ Y := by
  rw [← self,sub (hx.sub hy) hx hy,swap (X-Y) X,swap (X-Y) Y,
    sub hx hx hy,sub hy hx hy,swap Y X,self,self]
  ring

theorem transfer (hm : m ≤ m₀) (hx : StronglyMeasurable[m] X) (hy : Integrable Y μ)
    (hxy : Integrable (X*Y) μ) (he : μ[Y | m] =ᵐ[μ] Z) : pair μ X Y = pair μ X Z := by
  unfold pair
  rw [← integral_condExp hm (f := X*Y)]
  refine integral_congr_ae ((condExp_mul_of_stronglyMeasurable_left hx hxy hy).trans ?_)
  exact he.mono fun w h => by simp only [Pi.mul_apply,h]

theorem orthogonal (hm : m ≤ m₀) (hx : StronglyMeasurable[m] X)
    (hi : MemLp X 2 μ) (hy : MemLp Y 2 μ) (he : μ[Y | m] =ᵐ[μ] 0) :
    pair μ X Y = 0 := by
  let _ : MeasurableSpace Ω := m₀
  refine (transfer hm hx (hy.integrable one_le_two) (hi.integrable_mul hy) he).trans ?_
  simp [pair]

end RegularCapacity.Step
end

/-!
# Freezing bounded coefficients at the left endpoint
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z : Ω → ℝ}
variable {ι : Type*} [Fintype ι] {A W : ι → Ω → ℝ} {d : ℝ}

def pulse (A W : ι → Ω → ℝ) := ∑ i, A i * W i

def mass (μ : Measure Ω) (A : ι → Ω → ℝ) := ∑ i, second μ (A i)

structure Frozen (μ : Measure Ω) (m : MeasurableSpace Ω) (A W : ι → Ω → ℝ) : Prop where
  le : m ≤ m₀
  known : ∀ i, StronglyMeasurable[m] (A i)
  top : ∀ i, MemLp (A i) ⊤ μ
  two : ∀ i, MemLp (A i) 2 μ
  noise : ∀ i, MemLp (W i) 2 μ
  zero : ∀ i, μ[W i | m] =ᵐ[μ] 0

variable (H : Frozen μ m A W)
include H

omit [Fintype ι] [IsProbabilityMeasure μ] in
theorem Frozen.term (i : ι) : MemLp (A i * W i) 2 μ := (H.top i).mul (H.noise i)

omit [IsProbabilityMeasure μ] in
theorem Frozen.mem : MemLp (pulse A W) 2 μ := by
  have h := memLp_finsetSum Finset.univ (fun i _ => H.term i)
  simpa only [pulse,← Finset.sum_apply] using h

theorem Frozen.center : μ[pulse A W | m] =ᵐ[μ] 0 := by
  have hi (i : ι) : μ[A i * W i | m] =ᵐ[μ] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left (H.known i) ((H.term i).integrable one_le_two)
      ((H.noise i).integrable one_le_two)).trans ?_
    filter_upwards [H.zero i] with w hw
    simp [hw]
  refine (condExp_finsetSum (f := fun i => A i * W i)
    (fun i _ => (H.term i).integrable one_le_two) m).trans ?_
  filter_upwards [ae_all_iff.mpr hi] with w hw
  simp [Finset.sum_apply,hw]

theorem Frozen.response (hy : MemLp Y 2 μ)
    (hr : ∀ i, μ[W i * Y | m] =ᵐ[μ] d • A i) :
    pair μ (pulse A W) Y = d * mass μ A := by
  have hi (i : ι) (_ : i ∈ Finset.univ) : Integrable (A i * W i * Y) μ :=
    (H.term i).integrable_mul hy
  unfold pair pulse mass
  rw [Finset.sum_mul]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ hi,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i h => ?_
  have he := hi i h
  rw [mul_assoc] at he ⊢
  have hh := transfer H.le (H.known i) ((H.noise i).integrable_mul hy) he (hr i)
  refine hh.trans ?_
  rw [pair,second,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

end RegularCapacity.Step
end

/-!
# Exact isometry and error of one interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z : Ω → ℝ}
variable {ι : Type*} [Fintype ι] {A W : ι → Ω → ℝ} {d : ℝ}

variable [DecidableEq ι] (H : Frozen μ m A W)
include H

omit [IsProbabilityMeasure μ] in
theorem Frozen.diagonal
    (hc : ∀ i j, μ[W i * W j | m] =ᵐ[μ] fun _ => if i = j then d else 0) (i : ι) :
    μ[W i * pulse A W | m] =ᵐ[μ] d • A i := by
  have he : W i * pulse A W = ∑ j, A j * (W i * W j) := by
    rw [pulse,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hi (j : ι) : Integrable (A j * (W i * W j)) μ := by
    rw [mul_left_comm]
    exact (H.noise i).integrable_mul (H.term j)
  have hp (j : ι) : μ[A j * (W i * W j) | m] =ᵐ[μ]
      fun w => A j w * (if i = j then d else 0) := by
    refine (condExp_mul_of_stronglyMeasurable_left (H.known j) (hi j)
      ((H.noise i).integrable_mul (H.noise j))).trans ?_
    filter_upwards [hc i j] with w hw
    rw [Pi.mul_apply,hw]
  rw [he]
  refine (condExp_finsetSum (f := fun j => A j * (W i * W j))
    (fun j _ => hi j) m).trans ?_
  filter_upwards [ae_all_iff.mpr hp] with w hw
  simp [Finset.sum_apply,hw,mul_ite,mul_comm]

theorem Frozen.isometry
    (hc : ∀ i j, μ[W i * W j | m] =ᵐ[μ] fun _ => if i = j then d else 0) :
    second μ (pulse A W) = d * mass μ A :=
  (self (μ := μ) _).symm.trans (H.response H.mem (H.diagonal hc))

theorem Frozen.error
    (hc : ∀ i j, μ[W i * W j | m] =ᵐ[μ] fun _ => if i = j then d else 0)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) (ht : StronglyMeasurable[m] X)
    (he : μ[Y | m] =ᵐ[μ] X) (hp : pair μ (pulse A W) Y = d * mass μ A) :
    second μ (Y - X - pulse A W) = second μ Y - second μ X - d * mass μ A := by
  have hxy := transfer H.le ht (hy.integrable one_le_two) (hx.integrable_mul hy) he
  rw [minus (hy.sub hx) H.mem,minus hy hx, swap Y X,hxy,self, swap (Y-X) _,
    sub H.mem hy hx, hp,swap (pulse A W) X,orthogonal H.le ht hx H.mem H.center,H.isometry hc]
  ring

end RegularCapacity.Step
end
