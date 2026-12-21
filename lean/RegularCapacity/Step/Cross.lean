import RegularCapacity.Step.Four

/-!
# Quadratic variation of mixed increments
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} {m l : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X Y Z : Ω → ℝ}

theorem center_price (hm : m ≤ m₀) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (ht : StronglyMeasurable[m] Y) (he : μ[X | m] =ᵐ[μ] Y) :
    second μ (X-Y) ≤ second μ X := by
  have hg := transfer hm ht (hx.integrable one_le_two) (hy.integrable_mul hx) he
  rw [minus hx hy,swap X Y,hg,self]
  have hn : 0 ≤ second μ Y := integral_nonneg fun _ => sq_nonneg _
  linarith

omit [IsProbabilityMeasure μ] in
theorem crossed {r d : ℝ} (hd : 0 < d) (hr : 0 ≤ r)
    (hx : HasLaw X (gaussianReal 0 d.toNNReal) μ)
    (hy : MemLp Y 2 μ) (hb : ∀ w, ‖Y w‖ ≤ 2) :
    2*r*second μ (X * Y) ≤ d * (r^2 * normalFourth + 4 * second μ Y) := by
  have hi : MemLp X 4 μ := hx.hasGaussianLaw.memLp (by norm_num)
  have ha : Integrable (fun w => X w ^ 4) μ := by
    have he : (fun w => (X w^2)^2) = fun w => X w^4 := by ext; ring
    exact he ▸ (sq_four hi).integrable_sq
  have hu := ha.const_mul (r^2)
  have hv := hy.integrable_sq.const_mul (d^2 * 4)
  have h : d * (2*r*second μ (X * Y)) ≤ r^2 * (∫ w, X w ^ 4 ∂μ) + d^2*4*second μ Y := by
    unfold second
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add hu hv]
    apply integral_mono_of_nonneg _ (hu.add hv)
    · refine .of_forall fun w => ?_
      simp only [Pi.mul_apply,Pi.add_apply]
      have ha := hb w
      rw [Real.norm_eq_abs] at ha
      have hz : Y w ^ 2 ≤ 4 := by nlinarith [sq_abs (Y w),abs_nonneg (Y w)]
      nlinarith only [sq_nonneg (r * X w ^ 2 - d * Y w ^ 2),
        mul_nonneg (sq_nonneg (d*Y w)) (sub_nonneg.2 hz)]
    · exact .of_forall fun w => by simp only [Pi.zero_apply]; positivity
  rw [normal_fourth hd.le hx] at h
  exact le_of_mul_le_mul_left (h.trans (le_of_eq (by ring))) hd

end RegularCapacity.Step
end

/-!
# Elementary square estimates
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y Z : Ω → ℝ} {d : ℝ}

theorem second_add (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    second μ (X+Y) ≤ 2*(second μ X + second μ Y) := by
  have hv : 0 ≤ second μ (X-Y) := integral_nonneg fun _ => sq_nonneg _
  rw [minus hx hy] at hv
  rw [plus hx hy]
  linarith

theorem second_sub (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ) :
    second μ (X-Y) ≤ 2*(second μ X + second μ Y) := by
  have hv : 0 ≤ second μ (X+Y) := integral_nonneg fun _ => sq_nonneg _
  rw [plus hx hy] at hv
  rw [minus hx hy]
  linarith

theorem second_scaling (a : ℝ) (X : Ω → ℝ) :
    second μ (a • X) = a ^ 2 * second μ X := by
  simp only [second,Pi.smul_apply,smul_eq_mul,mul_pow,integral_const_mul]

theorem second_nonneg (X : Ω → ℝ) : 0 ≤ second μ X := integral_nonneg fun _ => sq_nonneg _

end RegularCapacity.Step
end

/-!
# A deterministic quadrature estimate on an arbitrary mesh
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
variable {s t : ℝ} {τ : ℕ → ℝ} {n : ℕ} {f : ℝ → ℝ}

theorem adjacent (hm : Monotone τ)
    (hi : ∀ k < n, IntegrableOn f (Ioo (τ k) (τ (k+1)))) :
    (∑ k ∈ Finset.range n, ∫ u in Ioo (τ k) (τ (k+1)), f u) = ∫ u in Ioo (τ 0) (τ n), f u := by
  have he {a b : ℝ} (h : a ≤ b) :
      (∫ u in Ioo a b, f u) = ∫ u in a..b, f u := by
    rw [intervalIntegral.integral_of_le h]
    exact setIntegral_congr_set Ioo_ae_eq_Ioc
  rw [he (hm (Nat.zero_le n)),← intervalIntegral.sum_integral_adjacent_intervals (a := τ)
    (fun k hk => (intervalIntegrable_iff_integrableOn_Ioo_of_le (hm (Nat.le_succ k))).mpr (hi k hk))]
  exact Finset.sum_congr rfl fun k _ => he (hm (Nat.le_succ k))

theorem quadratic (ht : s ≤ t) (hi : MemLp f 2 (volume.restrict (Ioo s t))) (a : ℝ) :
    2*a*(∫ u in Ioo s t, f u) ≤ (∫ u in Ioo s t, (f u)^2) + (t-s)*a^2 := by
  have h := (hi.integrable one_le_two).const_mul (2*a)
  have hp := hi.integrable_sq
  have hc : Integrable (fun _ => a^2) (volume.restrict (Ioo s t)) := integrable_const _
  have hh := integral_mono h (hp.add hc) (fun u => by
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (f u-a)])
  rw [integral_const_mul,integral_add' hp hc,setIntegral_const,Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.2 ht),smul_eq_mul] at hh
  exact hh

theorem quadrature (hm : Monotone τ) (hd : τ n - τ 0 ≤ 1)
    (hi : ∀ k < n, MemLp (fun u => f u-f (τ k)) 2 (volume.restrict (Ioo (τ k) (τ (k+1)))))
    (hf : ∀ k < n, IntegrableOn f (Ioo (τ k) (τ (k+1)))) :
    ((∫ u in Ioo (τ 0) (τ n), f u) -
      ∑ k ∈ Finset.range n, (τ (k+1)-τ k)*f (τ k))^2 ≤
      ∑ k ∈ Finset.range n, ∫ u in Ioo (τ k) (τ (k+1)), (f u-f (τ k))^2 := by
  let a := (∫ u in Ioo (τ 0) (τ n), f u) - ∑ k ∈ Finset.range n, (τ (k+1)-τ k)*f (τ k)
  have hh (k : ℕ) (hk : k ∈ Finset.range n) := quadratic (hm (Nat.le_succ k))
    (hi k (Finset.mem_range.mp hk)) a
  have hb := Finset.sum_le_sum hh
  have he : (∑ k ∈ Finset.range n, ∫ u in Ioo (τ k) (τ (k+1)), f u - f (τ k)) = a := by
    unfold a
    rw [← adjacent hm hf,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_sub (hf k (Finset.mem_range.mp hk)) (integrable_const _),
      setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_nonneg.2 (hm (Nat.le_succ k))),
      smul_eq_mul]
  rw [← Finset.mul_sum,he,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_range_sub τ] at hb
  change a^2 ≤ _
  linarith only [hb,mul_le_of_le_one_left (sq_nonneg a) hd]

end RegularCapacity.Step
end

/-!
# Controlling a product with one bounded factor
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
open ProbabilityTheory
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} {X Y Z : Ω → ℝ} {d : ℝ}

theorem bounded_mul {L : ℝ} (hx : MemLp X 2 μ) (hb : ∀ w, ‖Y w‖ ≤ L) :
    second μ (X * Y) ≤ L^2 * second μ X := by
  unfold second
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hx.integrable_sq.const_mul _)
  refine .of_forall fun w => ?_
  simp only [Pi.mul_apply,mul_pow]
  rw [mul_comm]
  have h := pow_le_pow_left₀ (norm_nonneg _) (hb w) 2
  rw [Real.norm_eq_abs,sq_abs] at h
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem bounded_cond {m : MeasurableSpace Ω} {L : ℝ} [IsProbabilityMeasure μ]
    (hm : m ≤ m₀) (hy : MemLp Y 2 μ) (hb : ∀ w, ‖Y w‖ ≤ L) :
    μ[Y * Y | m] ≤ᵐ[μ] fun _ => L^2 := by
  have hi : Integrable (fun _ => L^2) μ := integrable_const _
  have hv : (Y * Y) ≤ᵐ[μ] fun _ => L^2 := by
    refine .of_forall fun w => ?_
    have h := pow_le_pow_left₀ (norm_nonneg _) (hb w) 2
    rw [Real.norm_eq_abs,sq_abs,pow_two (Y w)] at h
    exact h
  have hu := condExp_mono (m := m) (hy.integrable_mul hy) hi hv
  rwa [condExp_of_stronglyMeasurable hm stronglyMeasurable_const hi] at hu

end RegularCapacity.Step
end
