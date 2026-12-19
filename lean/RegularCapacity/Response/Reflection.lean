import RegularCapacity.Response.Ramp

/-!
# An increment reflection preserves the past and bounds the paired payoff
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Response

open MeasureTheory Filter Topology Set
open ProbabilityTheory Projection RegularCapacity.Positive Brownian
open scoped InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {B : NNReal → Ω → ℝ} (H : IsPreBrownianReal B μ)
variable {D W : Lp ℝ 2 μ} {P : Columns.Path} {s t : NNReal}
open Bridge

def restore (s t : NNReal) (v : Paths × ℝ) : Paths := fun u => v.1 u + ramp s t u*v.2

theorem restore_meas (s t : NNReal) : Measurable (restore s t) :=
  Measurable.of_eval fun u => ((measurable_pi_apply u).comp measurable_fst).add
    (measurable_const.mul measurable_snd)

omit [IsProbabilityMeasure μ] in
theorem restore_eq (s t : NNReal) (ω : Ω) :
    restore s t (erase H s t ω,delta H s t ω) = sample H ω := by
  funext u
  simp [restore,erase,sample]

omit [IsProbabilityMeasure μ] in
theorem head_eq (h : s < t) (ω : Ω) :
    restrictPath s (erase H s t ω) = hist H s ω := by
  funext i
  simp [restrictPath,erase,ramp_start h i.property,hist]

theorem ordered_restore (h : s < t) (w : Paths) {g k : ℝ} (he : g ≤ k) :
    Ordered (restore s t (w,g)) (restore s t (w,k)) := by
  have eq (u : NNReal) : restore s t (w,k) u - restore s t (w,g) u =
      ramp s t u * (k-g) := by simp [restore,mul_sub]
  constructor
  · rw [eq]; exact mul_nonneg (ramp_nonneg h _) (sub_nonneg.2 he)
  intro i j hij
  dsimp only
  rw [eq,eq]
  exact mul_le_mul_of_nonneg_right (ramp_mono h hij) (sub_nonneg.2 he)

variable {p : Paths → ℝ}

theorem reflected_pair (h : s < t) (ht : t ≤ 1) (hp : Shape p) (w : Paths) (g : ℝ) :
    -2*g^2 ≤ p (restore s t (w,g))*g + p (restore s t (w,-g))*(-g) ∧
      p (restore s t (w,g))*g + p (restore s t (w,-g))*(-g) ≤ 0 := by
  rcases le_total 0 g with hg|hg
  · obtain ⟨ha,hb⟩ := hp.slope _ _ (ordered_restore h w (neg_le_self hg))
    simp only [restore,ramp_end h ht,one_mul,add_sub_add_left_eq_sub] at hb
    constructor
    · linarith only [mul_le_mul_of_nonneg_right hb hg]
    linarith only [mul_nonneg ha hg]
  obtain ⟨ha,hb⟩ := hp.slope _ _ (ordered_restore h w (show g ≤ -g by linarith))
  simp only [restore,ramp_end h ht,one_mul,add_sub_add_left_eq_sub] at hb
  constructor
  · linarith only [mul_le_mul_of_nonpos_right hb hg]
  linarith only [mul_nonpos_of_nonneg_of_nonpos ha hg]

variable {E : Set (Head s)}

def weight (E : Set (Head s)) (p : Paths → ℝ) (t : NNReal) (v : Paths × ℝ) :=
  ((fun u : Paths × ℝ => restrictPath s u.1) ⁻¹' E).indicator
    (fun u => p (restore s t u) * u.2) v

theorem weight_meas (he : MeasurableSet E) (hp : Shape p) (t : NNReal) :
    Measurable (weight E p t) :=
  ((hp.measurable.comp (restore_meas s t)).mul measurable_snd).indicator
    ((Measurable.of_eval fun i => (measurable_pi_apply i.1).comp measurable_fst) he)

omit [IsProbabilityMeasure μ] in
theorem weight_eq (h : s < t) (E : Set (Head s)) (p : Paths → ℝ) (ω : Ω) :
    weight E p t (erase H s t ω,delta H s t ω) =
      p (sample H ω) * (hist H s ⁻¹' E).indicator (delta H s t) ω := by
  by_cases hw : hist H s ω ∈ E <;> simp [weight,Set.indicator,restore_eq,head_eq H h,hw]

omit [IsProbabilityMeasure μ] in
theorem weight_bounds (h : s < t) (ht : t ≤ 1) (hp : Shape p)
    (E : Set (Head s)) (ω : Ω) :
    let v := weight E p t (erase H s t ω,delta H s t ω) +
      weight E p t (erase H s t ω,-delta H s t ω)
    (-2)*((hist H s ⁻¹' E).indicator (delta H s t) ω)^2 ≤ v ∧ v ≤ 0 := by
  by_cases hw : hist H s ω ∈ E
  · simpa only [weight,Set.indicator,mem_preimage,head_eq H h,hw,ite_true] using
      reflected_pair h ht hp (erase H s t ω) (delta H s t ω)
  simp [weight,Set.indicator,head_eq H h,hw]

end RegularCapacity.Response
end
