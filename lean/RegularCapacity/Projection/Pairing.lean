import RegularCapacity.Projection.Energy

/-!
# The adjoint pairing with a single terminal test

The Hilbert space J holds the row variables at a fixed time. In the
application b is the drift and d is the positive part of the volatility
deficit. The pointwise bound treats zero clock speeds explicitly.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology

open scoped InnerProductSpace

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
variable {C : Clock μ} {M z b d : ℝ → J} {e : ℝ}

def price (C : Clock μ) (b d : ℝ → J) (x : ℝ) :=
  ‖b x‖^2/C.P x + ‖d x‖^2/C.p x

def pairing (C : Clock μ) (M z b d : ℝ → J) (x : ℝ) :=
  ⟪M x,b x⟫_ℝ - ⟪(√(C.Q x)) • z x,d x⟫_ℝ

structure Admissible (C : Clock μ) (b d : ℝ → J) : Prop where
  drift : ∀ᵐ x ∂μ, C.P x = 0 → b x = 0
  volatility : ∀ᵐ x ∂μ, C.p x = 0 → d x = 0
  integrable : Integrable (price C b d) μ

theorem abs_young {x y : J} {r : ℝ} (hr : 0 ≤ r) (hy : r = 0 → y = 0) :
    2*|⟪x,y⟫_ℝ| ≤ r*‖x‖^2+‖y‖^2/r := by
  rcases hr.eq_or_lt with h|h
  · simp [hy h.symm,← h]
  rw [← sub_le_iff_le_add',le_div_iff₀ h]
  have hu := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x y) h.le
  nlinarith only [hu,sq_nonneg (r*‖x‖-‖y‖)]

omit [IsFiniteMeasure μ] in
theorem Admissible.young (h : Admissible C b d) (M z : ℝ → J) :
    ∀ᵐ x ∂μ, 2*|pairing C M z b d x| ≤ dualEnergy C M z x+price C b d x := by
  filter_upwards [h.drift,h.volatility] with x hb hd
  have hm := abs_young (x := M x) (C.physical x) hb
  have hz := abs_young (x := (√(C.Q x)) • z x) (C.nonneg x) hd
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (C.reference _)] at hz
  unfold pairing dualEnergy price
  linarith only [hm,hz,abs_sub ⟪M x,b x⟫_ℝ ⟪(√(C.Q x)) • z x,d x⟫_ℝ]

theorem Moments.pairing_integrable (h : Moments C M z e)
    (hb : Admissible C b d) (hf : AEStronglyMeasurable (pairing C M z b d) μ) :
    Integrable (pairing C M z b d) μ := by
  apply (h.energy.1.add hb.integrable).mono' hf
  filter_upwards [hb.young M z] with x hx
  rw [Real.norm_eq_abs,Pi.add_apply]
  linarith [abs_nonneg (pairing C M z b d x)]

theorem Moments.integrated (h : Moments C M z e)
    (hb : Admissible C b d) (hf : AEStronglyMeasurable (pairing C M z b d) μ)
    {S : Set ℝ} (hs : MeasurableSet S)
    (hz : ∀ᵐ x ∂μ, x ∉ S → pairing C M z b d x = 0) :
    2*(∫ x, pairing C M z b d x ∂μ) ≤ e + ∫ x in S, price C b d x ∂μ := by
  have hi := h.pairing_integrable hb hf
  have hu : ∀ᵐ x ∂μ, 2*pairing C M z b d x ≤
      dualEnergy C M z x+S.indicator (price C b d) x := by
    filter_upwards [hz,hb.young M z] with x hx hx'
    by_cases ha : x ∈ S
    · rw [Set.indicator_of_mem ha]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2)).trans hx'
    rw [hx ha,mul_zero,Set.indicator_of_notMem ha,add_zero]
    exact add_nonneg (mul_nonneg (C.physical _) (sq_nonneg _))
      (mul_nonneg (C.nonneg _) (mul_nonneg (C.reference _) (sq_nonneg _)))
  have hc := integral_mono_ae (hi.const_mul 2) (h.energy.1.add (hb.integrable.indicator hs)) hu
  simp only [Pi.add_apply] at hc
  rw [integral_const_mul,integral_add h.energy.1 (hb.integrable.indicator hs),
    integral_indicator hs] at hc
  exact hc.trans (add_le_add h.energy.2 le_rfl)

theorem Moments.terminal_bound (h : Moments C M z e)
    (hb : Admissible C b d) (hf : AEStronglyMeasurable (pairing C M z b d) μ)
    (he : (∫ x, pairing C M z b d x ∂μ) = e) :
    e ≤ ∫ x, price C b d x ∂μ := by
  have hu := h.integrated hb hf MeasurableSet.univ (Eventually.of_forall fun x hx =>
    (hx (Set.mem_univ x)).elim)
  rw [he,setIntegral_univ] at hu
  linarith

theorem Moments.tail_bound (h : Moments C M z e)
    (hb : Admissible C b d) (hf : AEStronglyMeasurable (pairing C M z b d) μ)
    (he : (∫ x, pairing C M z b d x ∂μ) = e)
    {r : ℝ} (hz : ∀ x, C.q x ≤ r → M x = 0) :
    e ≤ ∫ x in {x | r < C.t x}, price C b d x ∂μ := by
  have hs := measurableSet_lt (measurable_const (a := r)) C.time
  have hu := h.integrated hb hf hs (by
    filter_upwards [h.no_response hz] with x hx
    intro h'
    have ht := not_lt.mp (show ¬r < C.t x from h')
    rw [pairing,hz x ((C.dominated x).trans ht),hx ht,inner_zero_left,inner_zero_left,sub_zero])
  rw [he] at hu
  linarith

end RegularCapacity.Projection
end
