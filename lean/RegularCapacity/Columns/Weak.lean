import RegularCapacity.Columns.Localization

/-!
# Weak convergence tested against a moving state average

For the rate component only products of continuous time and space
tests are needed. The state average converges pointwise and is
uniformly bounded by the maximum of its test on the state space.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Columns

open MeasureTheory Filter Topology Set
open Endpoint

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem eval_bound {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ C > 0, ∀ M : Law, |M.eval f| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro M
  have he : ∀ᵐ x ∂M.μ, ‖f x‖ ≤ C := M.support.mono fun x hx => hC x hx
  apply le_trans _ (le_max_right _ _)
  simpa [Measure.real,Law.eval] using norm_integral_le_of_norm_le_const he

structure Weak (μ : Measure ℝ) (P : ℕ → Path) (Q : Path) : Prop where
  state : ∀ f, Continuous f → ∀ᵐ t ∂μ,
    Tendsto (fun n => ((P n).state t).eval f) atTop (𝓝 ((Q.state t).eval f))
  rate : ∀ ψ g, Continuous ψ → Continuous g →
    Tendsto (fun n => ∫ t, ψ t*((P n).rate t).eval g ∂μ) atTop
      (𝓝 (∫ t, ψ t*(Q.rate t).eval g ∂μ))

variable {P : ℕ → Path} {Q : Path} {f g : ℝ → ℝ}

def productTest (Q : Path) (f g : ℝ → ℝ) (t : ℝ) :=
  (Q.state t).eval f*(Q.rate t).eval g

theorem productTest_measurable (P : Path) (hf : Continuous f) (hg : Continuous g) :
    Measurable (productTest P f g) := (P.continuous f hf).measurable.mul (P.measurable g hg)

theorem Weak.product (H : Weak μ P Q) (hf : Continuous f) (hg : Continuous g) :
    BoundedWeakLimit μ (fun i => productTest (P i) f g) (productTest Q f g) := by
  obtain ⟨B,hB,hf'⟩ := eval_bound hf
  obtain ⟨C,hC,hg'⟩ := eval_bound hg
  have hb (P : Path) (t) : |productTest P f g t| ≤ B*C := by
    rw [productTest,abs_mul]
    exact mul_le_mul (hf' _) (hg' _) (abs_nonneg _) hB.le
  refine ⟨?_,fun i => productTest_measurable _ hf hg,
    productTest_measurable _ hf hg,B*C,mul_pos hB hC,fun _ => hb _,hb _⟩
  intro ψ hψ _ hp
  let a (M : Path) (t : ℝ) := ψ t*(M.state t).eval f
  let b (M : Path) (t : ℝ) := (M.rate t).eval g
  have ha (M) : Continuous (a M) := hψ.mul (M.continuous f hf)
  have hb' (M) : Measurable (b M) := M.measurable g hg
  have ht := H.rate (a Q) g (ha Q) hg
  have hB' (M t) : |a M t| ≤ B := by
    unfold a
    rw [abs_mul,abs_of_nonneg (hp t).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hp t).2).trans (hf' _)
  have hi (M N) : Integrable (fun t => a M t*b N t) μ := by
    apply bounded_integrable μ ((ha M).measurable.mul (hb' N)) (C := B*C)
    intro t
    rw [Pi.mul_apply,abs_mul]
    exact mul_le_mul (hB' _ _) (hg' _) (abs_nonneg _) hB.le
  have hd : Tendsto (fun n => ∫ t, (a (P n) t-a Q t)*b (P n) t ∂μ) atTop
      (𝓝 (∫ _t, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (B+B)*C)
    · exact fun n => (((ha (P n)).measurable.sub
        (ha Q).measurable).mul (hb' _)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      apply Eventually.of_forall
      intro t
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hB' _ _) (hB' _ _)))
        (hg' _) (abs_nonneg _) (by positivity)
    · filter_upwards [H.state f hf] with t hs
      have h₀ : Tendsto (fun n => a (P n) t-a Q t) atTop (𝓝 0) := by
        simpa only [sub_self] using (hs.const_mul (ψ t)).sub_const (ψ t*(Q.state t).eval f)
      exact h₀.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
        (a := C) (Eventually.of_forall fun _ => hg' _))
  simp only [integral_zero,sub_mul,integral_sub (hi _ _) (hi _ _)] at hd
  have he := hd.add ht
  simp only [productTest,← mul_assoc]
  simpa only [b,a,sub_add_cancel,zero_add] using he
end RegularCapacity.Columns
end
