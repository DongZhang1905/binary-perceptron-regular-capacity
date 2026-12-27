import RegularCapacity.Hybrids.Cube

/-!
# An exponential envelope for unbounded replacement values
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Hybrids

open MeasureTheory Filter Topology Set
open ProbabilityTheory Variation Spectral
open scoped Real
variable {E Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {σ : NNReal} {x y b u v z c t R : ℝ} {X : Ω → ℝ}

def weight (x : ℝ) := Real.exp (2*x) + Real.exp (-2*x)

def decay (R x : ℝ) := 12*Real.exp (-R)*weight x

def cost (σ : NNReal) (R : ℝ) := 12*Real.exp (-R)*(2*Real.exp (2*(σ:ℝ)))

theorem cost_nonneg (σ : NNReal) (R : ℝ) : 0 ≤ cost σ R := by
  unfold cost
  positivity

theorem decay_nonneg (R x : ℝ) : 0 ≤ decay R x := by
  unfold decay weight
  positivity

theorem dominates (hx : R ≤ |x|) : 4*(1+x^2) ≤ decay R x := by
  have h₁ := Real.pow_div_factorial_le_exp |x| (abs_nonneg _) 2
  norm_num [Nat.factorial] at h₁
  have h₂ := Real.one_le_exp_iff.mpr (abs_nonneg x)
  have h₃ : Real.exp (2*|x|) ≤ weight x := by
    simpa only [weight,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),neg_mul] using
      SmallBall.exp_abs (2*x)
  have h₄ : Real.exp |x| ≤ Real.exp (-R)*weight x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  unfold decay
  linarith only [h₁,h₂,h₄]

theorem change_bound (hR : 1 ≤ R) (hc : |c| ≤ R) (hx : |x| ≤ R) :
    |(x-c)/(2*R)| ≤ 1 := by
  have hr : 0 < 2*R := by linarith
  rw [abs_div,abs_of_pos hr,div_le_one hr]
  linarith only [abs_sub x c,hc,hx]

theorem large_bound (hR : 1 ≤ R) (hc : |c| ≤ R) (hx : R ≤ |x|) :
    |(x-c)/(2*R)| ≤ |x| := by
  have hr : 0 < 2*R := by linarith
  rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
  nlinarith only [abs_sub x c,hc,hx,mul_le_mul_of_nonneg_left hR (abs_nonneg x)]

def cutoff (R c x : ℝ) := if |x| ≤ R then (x-c)/(2*R) else 0

theorem cutoff_le (hR : 1 ≤ R) (hc : |c| ≤ R) (x : ℝ) :
    |cutoff R c x| ≤ 1 := by
  unfold cutoff
  split
  · exact change_bound hR hc ‹_›
  simp

theorem remainder (hR : 1 ≤ R) (hc : |c| ≤ R) (hb : |b| ≤ 1) (hu : |u| ≤ 1)
    (hv : |v| ≤ 1) (F : ℝ → ℝ) (hF : ∀ t, |F t| ≤ 1) (x : ℝ) :
    |F ((x-c)/(2*R)) - interp b u v ((x-c)/(2*R))| ≤
      |F (cutoff R c x) - interp b u v (cutoff R c x)| + decay R x := by
  by_cases hx : |x| ≤ R
  · simp only [cutoff,ite_eq_left hx]
    exact le_add_of_nonneg_right (decay_nonneg _ _)
  have ht := large_bound hR hc (not_le.mp hx).le
  refine le_add_of_nonneg_of_le (abs_nonneg _) ((interp_bound hb hu hv (hF _) _).trans ?_)
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (sq_le_sq.mpr ht)) (by norm_num))
    (dominates (not_le.mp hx).le)

end RegularCapacity.Hybrids
end

/-!
# Exponential tails and exact equality for the quadratic interpolant
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Hybrids

open MeasureTheory Filter Topology Set
open ProbabilityTheory Variation Spectral
open scoped Real
variable {E Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {σ : NNReal} {x y b u v z c t R : ℝ} {X : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem decay_int (hx : HasSubgaussianMGF X σ μ) (R : ℝ) :
    Integrable (fun ω => decay R (X ω)) μ ∧
    (∫ ω, decay R (X ω) ∂μ) ≤ cost σ R := by
  have hi : Integrable (fun ω => weight (X ω)) μ :=
    (hx.integrable_exp_mul 2).add (hx.integrable_exp_mul (-2))
  refine ⟨hi.const_mul _,?_⟩
  unfold decay cost
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold weight
  rw [integral_add (hx.integrable_exp_mul 2) (hx.integrable_exp_mul (-2)),two_mul]
  apply add_le_add
  · simpa only [mgf,show (σ:ℝ)*2^2/2 = 2*σ by ring] using hx.mgf_le 2
  simpa only [mgf,show (σ:ℝ)*(-2)^2/2 = 2*σ by ring] using hx.mgf_le (-2)

structure Law (σ : NNReal) (ν : Measure ℝ) : Prop where
  mgf : HasSubgaussianMGF id σ ν
  mean : (∫ x, x ∂ν) = 0
  unit : (∫ x, x^2 ∂ν) = 1

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

def quad (u v b c R x : ℝ) := interp b u v ((x-c)/(2*R))

def coeff (b u v R : ℝ) := ((u+v)/2-b)/(2*R)^2

theorem quad_eq (u v b c R x : ℝ) :
    quad u v b c R x = quad u v b c R 0 +
      ((u-v)/2/(2*R) - 2*c*coeff b u v R)*x + coeff b u v R*x^2 := by
  unfold quad interp coeff
  ring

theorem Law.evaluate (h : Law σ ν) (u v b c R : ℝ) :
    Integrable (quad u v b c R) ν ∧
    (∫ x, quad u v b c R x ∂ν) = quad u v b c R 0 + coeff b u v R := by
  have hi : MemLp (fun x : ℝ => x) 2 ν := by simpa using! h.mgf.memLp 2
  let A := (u-v)/2/(2*R) - 2*c*coeff b u v R
  let B := coeff b u v R
  let D := quad u v b c R 0
  have hl := (hi.integrable (by norm_num)).const_mul A
  have hs := hi.integrable_sq.const_mul B
  have hd := integrable_const (μ := ν) D
  have he : quad u v b c R = fun x => D + A*x + B*x^2 := funext (quad_eq _ _ _ _ _)
  constructor
  · rw [he];exact (hd.add hl).add hs
  change (∫ x, quad u v b c R x ∂ν) = D+B
  conv_lhs => rw [he]
  have hdl : Integrable (fun x => D+A*x) ν := hd.add hl
  dsimp only
  rw [integral_add hdl hs,integral_add hd hl,integral_const_mul,integral_const_mul,
    h.mean,h.unit,integral_const,probReal_univ,one_smul]
  ring

end RegularCapacity.Hybrids
end

/-!
# Matching moments under a uniform interval remainder
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Hybrids

open MeasureTheory Filter Topology Set
open ProbabilityTheory Variation Spectral
open scoped Real
variable {E Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {σ : NNReal} {x y b u v z c t R : ℝ} {X : Ω → ℝ}
variable {ν ξ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
  {F : ℝ → ℝ} {d D : ℝ}

theorem int_one (hm : Measurable X) (hX : ∀ ω, |X ω| ≤ 1) : Integrable X μ :=
  (integrable_const (μ := μ) (1:ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hX ω)

theorem mean_one (hX : ∀ ω, |X ω| ≤ 1) : |∫ ω, X ω ∂μ| ≤ 1 := by
  by_cases hi : Integrable X μ
  · refine abs_integral_le_integral_abs.trans ?_
    simpa using integral_mono hi.abs (integrable_const 1) hX
  simp [integral_undef hi]

def discrepancy (F : ℝ → ℝ) (b t : ℝ) := |F t - interp b (F 1) (F (-1)) t|

theorem worst (b : ℝ) (hf : Continuous F) :
    ∃ t : ℝ, |t| ≤ 1 ∧ ∀ x, |x| ≤ 1 → discrepancy F b x ≤ discrepancy F b t := by
  have hc : Continuous (discrepancy F b) := by unfold discrepancy interp; fun_prop
  obtain ⟨y,hy,h⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-1:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) hc.continuousOn
  exact ⟨y,abs_le.mpr hy,fun _ h' => h (abs_le.mp h')⟩

def predicted (F : ℝ → ℝ) (b c R : ℝ) :=
  quad (F 1) (F (-1)) b c R 0 + coeff b (F 1) (F (-1)) R

theorem Law.error (h : Law σ ν) (hR : 1 ≤ R) (hc : |c| ≤ R)
    (hb : |b| ≤ 1) (hf : Continuous F) (hF : ∀ t, |F t| ≤ 1)
    (hd : ∀ t, |t| ≤ 1 → discrepancy F b t ≤ d) :
    |(∫ x, F ((x-c)/(2*R)) ∂ν) - predicted F b c R| ≤ d + cost σ R := by
  obtain ⟨hi,he⟩ := h.evaluate (F 1) (F (-1)) b c R
  have ht : Integrable (fun x => F ((x-c)/(2*R))) ν :=
    int_one (by fun_prop) (fun _ => hF _)
  obtain ⟨hu,hv⟩ := decay_int h.mgf R
  rw [predicted,← he,← integral_sub ht hi]
  have hl : ∀ x, |F ((x-c)/(2*R))-quad (F 1) (F (-1)) b c R x| ≤ d + decay R x :=
    fun x => (remainder hR hc hb (hF _) (hF _) F hF x).trans
      (add_le_add (hd _ (cutoff_le hR hc x)) le_rfl)
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (ht.sub hi).abs ((integrable_const d).add hu) hl).trans ?_)
  rw [integral_add' (integrable_const _) hu,integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl hv

theorem Law.pair (h : Law σ ν) (h' : Law σ ξ) (hR : 1 ≤ R) (hc : |c| ≤ R)
    (hb : |b| ≤ 1) (hf : Continuous F) (hF : ∀ t, |F t| ≤ 1)
    (hd : ∀ t, |t| ≤ 1 → discrepancy F b t ≤ d) :
    |(∫ x, F ((x-c)/(2*R)) ∂ν) - ∫ x, F ((x-c)/(2*R)) ∂ξ| ≤ 2*(d+cost σ R) := by
  simpa only [two_mul,abs_sub_comm (predicted F b c R)] using
    (abs_sub_le _ (predicted F b c R) _).trans
      (add_le_add (h.error hR hc hb hf hF hd)
        ((abs_sub_comm _ _).trans_le (h'.error hR hc hb hf hF hd)))

end RegularCapacity.Hybrids
end
