import RegularCapacity.GaussianPath.Tests
import RegularCapacity.Step.Predict

/-!
# A common square integrable envelope from exponential level events
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem exp_square (C : ℝ) :
    Summable (fun k : ℕ => 4*Real.exp (-(k:ℝ))*(C*((k:ℝ)+2))^2) := by
  have h (i : ℕ) : Summable (fun k : ℕ => (k:ℝ)^i * Real.exp (-(k:ℝ))) := by
    simpa only [neg_mul,one_mul] using Real.summable_pow_mul_exp_neg_nat_mul i zero_lt_one
  refine (((h 2).add (((h 1).add (h 0)).mul_left 4)).mul_left (4*C^2)).congr (fun k => ?_)
  ring

def envelopeTerm (C : ℝ) (D : ℕ → Set Ω) : ℕ → Ω → ℝ
  | 0 => fun _ => C^2
  | k+1 => (D k).indicator (fun _ => (C*((k:ℝ)+2))^2)

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem envelopeTerm_nonneg (C : ℝ) (D : ℕ → Set Ω) (k : ℕ) (w : Ω) :
    0 ≤ envelopeTerm C D k w := by
  cases k with
  | zero => exact sq_nonneg _
  | succ k => exact indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem cover (C : ℝ) (hc : 0 < C) (D : ℕ → Set Ω)
    (hm : ∀ k, MeasurableSet (D k))
    (hr : ∀ k, μ.real (D k) ≤ 4*Real.exp (-(k:ℝ))) :
    ∃ B : Ω → ℝ, MemLp B 2 μ ∧ (∀ w, 0 ≤ B w) ∧
      ∀ᵐ w ∂μ, ∃ k : ℕ, w ∉ D k ∧ C*((k:ℝ)+1) ≤ B w := by
  classical
  let f := envelopeTerm C D
  have hi : ∀ k, Integrable (f k) μ
    | 0 => integrable_const _
    | k+1 => (integrable_const _).indicator (hm k)
  have hz : Summable (fun k => ∫ w, f k w ∂μ) := by
    apply (summable_nat_add_iff 1).mp
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (envelopeTerm_nonneg _ _ _))
      (fun k => ?_) (exp_square C)
    simp only [f,envelopeTerm,integral_indicator_const _ (hm k),smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hr k) (sq_nonneg _)
  have hn (k) (w) : ‖f k w‖ = f k w := Real.norm_of_nonneg (envelopeTerm_nonneg _ _ _ _)
  have hsum : Summable (fun k => ∫ w, ‖f k w‖ ∂μ) := by simp only [hn]; exact hz
  let g (w : Ω) := ∑' k, f k w
  have hg : Integrable g μ := by
    refine Integrable.of_integral_ne_zero ?_
    rw [show (∫ w, g w ∂μ) = ∑' k, ∫ w, f k w ∂μ from
      (integral_tsum_of_summable_integral_norm hi hsum).symm]
    exact (hz.tsum_pos (fun k => integral_nonneg (envelopeTerm_nonneg _ _ k)) 0 (by
      simp [f,envelopeTerm]; positivity)).ne'
  have hp (w) : 0 ≤ g w := tsum_nonneg fun _ => envelopeTerm_nonneg _ _ _ _
  refine ⟨fun w => Real.sqrt (g w),?_,fun w => Real.sqrt_nonneg _,?_⟩
  · apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hg.aestronglyMeasurable)).mpr
    simpa only [Real.sq_sqrt (hp _)] using hg
  have hD := Summable.of_nonneg_of_le (fun i => show 0 ≤ μ.real (D i) from measureReal_nonneg)
    hr (Real.summable_exp_neg_nat.mul_left 4)
  have hu : ∑' k, μ (D k) ≠ ⊤ := by
    have he := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hD
    simp only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
    rw [← he]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hu] with w hw
  have ht : Summable (fun k => f k w) := by
    apply (summable_nat_add_iff 1).mp
    exact summable_zero.congr_atTop (hw.mono fun k hk => by simp only [f,envelopeTerm,indicator_of_notMem hk])
  have he : ∃ n, w ∉ D n := hw.exists
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (ht.le_tsum (Nat.find he) fun k _ => envelopeTerm_nonneg _ _ k w)
  cases h : Nat.find he with
  | zero => simp [f,envelopeTerm]
  | succ k =>
    have hh : w ∈ D k := not_not.mp (Nat.find_min he (by omega : k < Nat.find he))
    simp only [f,envelopeTerm,indicator_of_mem hh,Nat.cast_succ]
    exact le_of_eq (by ring)

end RegularCapacity.Step
end
