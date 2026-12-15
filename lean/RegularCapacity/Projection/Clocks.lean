import RegularCapacity.Projection.Past

/-!
# Projection through two possibly flat clocks

The stochastic inputs are the martingale representation isometry
and the two covariance formulas for each terminal test. The correction
is defined by the adjoint of the observation isometry. Testing it
against itself and its residual gives all the remaining-cost bounds.
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Projection

open MeasureTheory Filter Topology
open scoped InnerProductSpace

variable {μ : Measure ℝ} [IsFiniteMeasure μ]
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup J] [InnerProductSpace ℝ J]
variable [CompleteSpace H] [CompleteSpace J]

variable {C : Clock μ} {F : Past H} {i : H →ₗᵢ[ℝ] J} {Y one : J} {Z : H}
variable {b c : ℝ → J}

def viewed (C : Clock μ) (F : Past H) (i : H →ₗᵢ[ℝ] J) (ξ : H) (x : ℝ) :=
  i (F.predict (C.q x) ξ)

def shortfall (C : Clock μ) (one : J) (c : ℝ → J) (x : ℝ) :=
  (√(C.Q x)) • one - c x

def rowCov (C : Clock μ) (M z b c : ℝ → J) (x : ℝ) :=
  ⟪M x,b x⟫_ℝ + √(C.Q x)*⟪z x,c x⟫_ℝ

def sourceCov (C : Clock μ) (one : J) (z : ℝ → J) (x : ℝ) :=
  C.Q x*⟪z x,one⟫_ℝ

omit [IsFiniteMeasure μ] [CompleteSpace J] in
theorem pairing_eq (C : Clock μ) (M z b c : ℝ → J) (one : J) :
    pairing C M z b (shortfall C one c) = rowCov C M z b c - sourceCov C one z := by
  funext x
  rw [Pi.sub_apply,pairing,shortfall,rowCov,sourceCov,
    real_inner_smul_left,inner_sub_right,real_inner_smul_right]
  linarith only [congrArg (fun u => u*⟪z x,one⟫_ℝ) (Real.sq_sqrt (C.reference x))]

structure Representation (C : Clock μ) (F : Past H) (i : H →ₗᵢ[ℝ] J)
    (Y one : J) (Z : H) (b c : ℝ → J) : Prop where
  test : ∀ ξ : H, ∃ z : ℝ → J,
    Nonempty (Moments C (viewed C F i ξ) z (‖ξ‖^2)) ∧
    Integrable (rowCov C (viewed C F i ξ) z b c) μ ∧
    Integrable (sourceCov C one z) μ ∧
    ⟪Y,i ξ⟫_ℝ = (∫ x, rowCov C (viewed C F i ξ) z b c x ∂μ) ∧
    ⟪Z,ξ⟫_ℝ = (∫ x, sourceCov C one z x ∂μ)

omit [IsFiniteMeasure μ] in
theorem Representation.test_correction (h : Representation C F i Y one Z b c) (ξ : H) :
    ∃ z : ℝ → J, Nonempty (Moments C (viewed C F i ξ) z (‖ξ‖^2)) ∧
      Integrable (pairing C (viewed C F i ξ) z b (shortfall C one c)) μ ∧
      (∫ x, pairing C (viewed C F i ξ) z b (shortfall C one c) x ∂μ) =
        ⟪correction i Y Z,ξ⟫_ℝ := by
  obtain ⟨z,hm,ha,hb,h₁,h₂⟩ := h.test ξ
  refine ⟨z,hm,?_,?_⟩
  · rw [pairing_eq]
    exact ha.sub hb
  · simp only [pairing_eq,Pi.sub_apply,integral_sub ha hb,
      correction_inner,h₁,h₂]

theorem Representation.project (h : Representation C F i Y one Z b c)
    (ha : Admissible C b (shortfall C one c)) :
    let D := correction i Y Z
    let cost := price C b (shortfall C one c)
    ‖D‖^2 ≤ (∫ x, cost x ∂μ) ∧
      ∀ r, ‖F.residual r D‖^2 ≤ (∫ x in {x | r < C.t x}, cost x ∂μ) := by
  intro D cost
  constructor
  · obtain ⟨z,⟨hm⟩,hi,he⟩ := h.test_correction D
    exact hm.terminal_bound ha hi.1 (he.trans (real_inner_self_eq_norm_sq D))
  · intro r
    obtain ⟨z,⟨hm⟩,hi,he⟩ := h.test_correction (F.residual r D)
    apply hm.tail_bound ha hi.1 (he.trans (F.residual_inner r D))
    intro x hx
    rw [viewed,F.earlier hx,map_zero]

def Within (F : Past H) (a total : ℝ) (tail : ℝ → ℝ) (D : H) : Prop :=
  a*‖D‖^2 ≤ total ∧ ∀ r ∈ Set.Icc (0:ℝ) 1, a*‖F.residual r D‖^2 ≤ tail r

theorem Representation.within (h : Representation C F i Y one Z b c)
    (ha : Admissible C b (shortfall C one c))
    {a total : ℝ} {tail w : ℝ → ℝ}
    (hp : 0 ≤ a) (hw : Integrable w μ)
    (hc : ∀ᵐ x ∂μ, a*price C b (shortfall C one c) x ≤ w x)
    (hu : (∫ x, w x ∂μ) ≤ total)
    (ht : ∀ r ∈ Set.Icc (0:ℝ) 1, (∫ x in {x | r < C.t x}, w x ∂μ) ≤ tail r) :
    Within F a total tail (correction i Y Z) := by
  obtain ⟨hd,hres⟩ := h.project ha
  constructor
  · apply (mul_le_mul_of_nonneg_left hd hp).trans
    rw [← integral_const_mul]
    exact (integral_mono_ae (ha.integrable.const_mul _) hw hc).trans hu
  · intro r hr
    apply (mul_le_mul_of_nonneg_left (hres r) hp).trans
    rw [← integral_const_mul]
    exact (integral_mono_ae (ha.integrable.const_mul _).integrableOn hw.integrableOn
      (ae_restrict_of_ae hc)).trans (ht r hr)

end RegularCapacity.Projection
end
