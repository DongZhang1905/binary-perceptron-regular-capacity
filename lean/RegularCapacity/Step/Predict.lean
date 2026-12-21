import RegularCapacity.Step.Contract
import RegularCapacity.Gaussian.OperatorTail

/-!
# Conditional covariance for elementary sums with square integrable products
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z : Ω → ℝ}
variable {ι : Type*} [Fintype ι] {A W : ι → Ω → ℝ} {d : ℝ}

structure Predict (μ : Measure Ω) (m : MeasurableSpace Ω) (A W : ι → Ω → ℝ) : Prop where
  le : m ≤ m₀
  known : ∀ i, StronglyMeasurable[m] (A i)
  two : ∀ i, MemLp (A i) 2 μ
  noise : ∀ i, MemLp (W i) 2 μ
  term : ∀ i, MemLp (A i * W i) 2 μ
  zero : ∀ i, μ[W i | m] =ᵐ[μ] 0

omit [IsProbabilityMeasure μ] [Fintype ι] in
theorem Frozen.predict (H : Frozen μ m A W) : Predict μ m A W :=
  ⟨H.le,H.known,H.two,H.noise,H.term,H.zero⟩

variable (H : Predict μ m A W)
include H

omit [IsProbabilityMeasure μ] in
theorem Predict.mem : MemLp (pulse A W) 2 μ :=
  memLp_finsetSum' _ (fun i _ => H.term i)

theorem Predict.center : μ[pulse A W | m] =ᵐ[μ] 0 :=
  sums_zero (fun i _ => (H.term i).integrable one_le_two) fun i _ =>
    times_zero (H.known i) ((H.noise i).integrable one_le_two)
      ((H.term i).integrable one_le_two) (H.zero i)

variable [DecidableEq ι]

omit [IsProbabilityMeasure μ] in
theorem Predict.diagonal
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


omit [IsProbabilityMeasure μ] in
theorem Predict.square
    (hc : ∀ i j, μ[W i * W j | m] =ᵐ[μ] fun _ => if i = j then d else 0) :
    μ[pulse A W * pulse A W | m] =ᵐ[μ] d • ∑ i, A i * A i := by
  have hi (i) (_ : i ∈ Finset.univ) := (H.term i).integrable_mul H.mem
  have he (i : ι) : μ[A i * W i * pulse A W | m] =ᵐ[μ] d • (A i * A i) := by
    have hv := hi i (Finset.mem_univ _)
    rw [mul_assoc] at hv ⊢
    refine (condExp_mul_of_stronglyMeasurable_left (H.known i) hv
      ((H.noise i).integrable_mul H.mem)).trans ?_
    filter_upwards [H.diagonal hc i] with w hw
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,hw]
    ring
  rw [show pulse A W * pulse A W = ∑ i, A i * W i * pulse A W from
    Finset.sum_mul _ _ _]
  refine (condExp_finsetSum hi m).trans ?_
  filter_upwards [ae_all_iff.mpr he] with w hw
  simp only [Finset.smul_sum,Finset.sum_apply,hw]

theorem Predict.restricted {D : Set Ω} (hD : MeasurableSet[m] D)
    (hc : ∀ i j, μ[W i * W j | m] =ᵐ[μ] fun _ => if i = j then d else 0) :
    second (μ.restrict D) (pulse A W) = d * mass (μ.restrict D) A := by
  rw [← self,pair,← setIntegral_condExp H.le (H.mem.integrable_mul H.mem) hD]
  refine (integral_congr_ae (ae_restrict_of_ae (H.square hc))).trans ?_
  have hi (i) (_ : i ∈ Finset.univ) :=
    ((H.two i).integrable_mul (H.two i)).integrableOn (s := D)
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,integral_const_mul,integral_finsetSum _ hi]
  simp only [Pi.mul_apply,mass,second,pow_two]

end RegularCapacity.Step
end

/-!
# Localizing past tests and comparing second moments
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} {m l : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z : Ω → ℝ}

theorem restricted_zero {D : Set Ω} (hm : m ≤ m₀) (hD : MeasurableSet[m] D)
    (hx : StronglyMeasurable[m] X) (hi : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (he : μ[Y | m] =ᵐ[μ] 0) : pair (μ.restrict D) X Y = 0 := by
  rw [pair,← setIntegral_condExp hm (hi.integrable_mul hy) hD]
  have hz := times_zero hx (hy.integrable one_le_two) (hi.integrable_mul hy) he
  rw [integral_congr_ae (ae_restrict_of_ae hz),integral_zero']

omit [IsProbabilityMeasure μ] in
theorem second_mono {ν : Measure Ω} (hx : MemLp X 2 μ) (hν : ν ≤ μ) :
    second ν X ≤ second μ X :=
  integral_mono_measure hν (.of_forall fun _ => sq_nonneg _) hx.integrable_sq

omit [IsProbabilityMeasure μ] in
theorem compare_sq {ν : Measure Ω} {b : ℝ} (hb : 0 < b) (hν : ν ≤ μ)
    (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    |second ν X - second ν Y| ≤ b * second ν X + (1+b⁻¹) * second μ (X-Y) := by
  have hi := hx.mono_measure hν
  have hj := hy.mono_measure hν
  have ht := (hi.sub hj).integrable_sq
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (second_mono
    (hx.sub hy) hν) (show 0 ≤ 1 + b⁻¹ by positivity)))
  unfold second
  rw [← integral_sub hi.integrable_sq hj.integrable_sq,← integral_const_mul,
    ← integral_const_mul,← integral_add (hi.integrable_sq.const_mul _) (ht.const_mul _)]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hi.integrable_sq.const_mul b).add (ht.const_mul _))
    (.of_forall fun w => ?_)
  simp only [Real.norm_eq_abs,Pi.sub_apply]
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hb
    field_simp
    nlinarith only [sq_nonneg (b*X w + (X w-Y w)),mul_nonneg hb.le (sq_nonneg (X w-Y w))]
  · apply le_of_mul_le_mul_left _ hb
    field_simp
    nlinarith only [sq_nonneg (b*X w - (X w-Y w)),mul_nonneg hb.le (sq_nonneg (X w-Y w))]

end RegularCapacity.Step
end

/-!
# A mean bound from integer level estimates
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} {m l : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z : Ω → ℝ}

def tailSum : ℝ := 1 + ∑' k : ℕ, 2*Real.exp (-(k : ℝ))

theorem tailSum_pos : 0 < tailSum := by
  have h : 0 ≤ ∑' k : ℕ, 2*Real.exp (-(k : ℝ)) := tsum_nonneg fun _ => by positivity
  unfold tailSum
  linarith

theorem mean_level {C : ℝ} (hc : 0 < C) (hf : ∀ w, 0 ≤ X w)
    (ht : ∀ k : ℕ, Spectral.risk μ (fun w => X w ≤ C * ((k : ℝ) + 1)) ≤
      2*Real.exp (-(k : ℝ))) : (∫ w, X w ∂μ) ≤ C * tailSum := by
  by_cases hi : Integrable X μ
  · let D (k : ℕ) := {w | ¬ X w ≤ C * ((k : ℝ) + 1)}
    let f (k : ℕ) (w : Ω) := min (X w) (C * ((k : ℝ) + 1))
    have hu (k : ℕ) : Integrable (f k) μ := hi.inf (integrable_const _)
    have he (k : ℕ) : (∫ w, f k w ∂μ) ≤
        C * (1 + ∑ i ∈ Finset.range k, 2*Real.exp (-(i : ℝ))) := by
      induction k with
      | zero =>
        refine (integral_mono (hu 0) (integrable_const C) (fun w => ?_)).trans (by simp)
        simp [f]
      | succ k ih =>
        have hd := measurableSet_toMeasurable μ (D k)
        have hj := (integrable_const (μ := μ) C).indicator hd
        have hp : f (k+1) ≤ f k + (toMeasurable μ (D k)).indicator (fun _ => C) := by
          intro w
          simp only [Pi.add_apply,f,Nat.cast_succ]
          by_cases hw : w ∈ toMeasurable μ (D k)
          · rw [indicator_of_mem hw]
            rcases le_total (X w) (C*((k:ℝ)+1)) with hx|hx
            · rw [min_eq_left hx]
              exact (min_le_left _ _).trans (le_add_of_nonneg_right hc.le)
            · rw [min_eq_right hx]
              exact (min_le_right _ _).trans (le_of_eq (by ring))
          · have hx : X w ≤ C * ((k : ℝ) + 1) :=
              not_not.mp (fun h => hw (subset_toMeasurable _ (D k) h))
            rw [indicator_of_notMem hw,min_eq_left hx,add_zero]
            exact min_le_left _ _
        refine (integral_mono (hu (k+1)) ((hu k).add hj) hp).trans ?_
        rw [integral_add' (hu k) hj,integral_indicator_const _ hd,smul_eq_mul,
          Measure.real_def,measure_toMeasurable,Finset.sum_range_succ]
        have h₀ : (μ (D k)).toReal ≤ 2*Real.exp (-(k : ℝ)) := ht k
        linarith only [ih,mul_le_mul_of_nonneg_right h₀ hc.le]
    have hs := Real.summable_exp_neg_nat.mul_left (2:ℝ)
    have hd : Tendsto (fun k : ℕ => C * ((k:ℝ)+1)) atTop atTop :=
      (tendsto_atTop_mono (fun k : ℕ => show (k:ℝ) ≤ (k:ℝ)+1 from le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).const_mul_atTop hc
    have hv := tendsto_integral_of_dominated_convergence (F := f) X
      (fun k => (hu k).aestronglyMeasurable) hi
      (fun k => .of_forall fun w => by
        rw [Real.norm_of_nonneg (show 0 ≤ f k w from le_min (hf w) (by positivity))]
        exact min_le_left _ _) (f := X) (by
          refine .of_forall fun w => tendsto_const_nhds.congr' ?_
          filter_upwards [hd.eventually (eventually_ge_atTop (X w))] with k hk
          exact (min_eq_left hk).symm)
    exact le_of_tendsto hv (.of_forall fun k => (he k).trans <|
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (hs.sum_le_tsum _ (fun _ _ => by positivity))) hc.le)
  rw [integral_undef hi]
  exact mul_nonneg hc.le tailSum_pos.le

end RegularCapacity.Step
end
