import RegularCapacity.GaussianPath.Tests

/-!
# Scalar processes with a conditional variance formula and an integrable envelope
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : ℝ → MeasurableSpace Ω} {M Q : ℝ → Ω → ℝ} {s t : ℝ}
variable {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}
open GaussianPath (Mesh)

def squareStep (M Q : ℝ → Ω → ℝ) (s t : ℝ) (w : Ω) :=
  (M t w-M s w)^2 - (Q t w-Q s w)

structure Characteristics (μ : Measure Ω) (m : ℝ → MeasurableSpace Ω)
    (M Q : ℝ → Ω → ℝ) (B : Ω → ℝ) : Prop where
  le : ∀ s, m s ≤ m₀
  mono : Monotone m
  adapted : ∀ {s}, 0 ≤ s → s ≤ 1 → StronglyMeasurable[m s] (M s) ∧
    StronglyMeasurable[m s] (Q s)
  paths : ∀ w, ContinuousOn (fun u => M u w) (Icc 0 1) ∧
    ContinuousOn (fun u => Q u w) (Icc 0 1)
  bound : MemLp B 2 μ
  control : ∀ᵐ w ∂μ, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
    0 ≤ Q t w-Q s w ∧ (M t w-M s w)^2 + (Q t w-Q s w) ≤ B w
  variance : ∀ {s t}, 0 ≤ s → s ≤ t → t ≤ 1 → s < 1 →
    μ[squareStep M Q s t | m s] =ᵐ[μ] 0

namespace Characteristics
variable {B : Ω → ℝ} (h : Characteristics μ m M Q B)
include h

omit [IsProbabilityMeasure μ] in
theorem known (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    StronglyMeasurable[m t] (squareStep M Q s t) := by
  obtain ⟨hs₁,hs₂⟩ := h.adapted hs (ht.trans hr)
  obtain ⟨ht₁,ht₂⟩ := h.adapted (hs.trans ht) hr
  exact ((ht₁.sub (hs₁.mono (h.mono ht))).pow 2).sub (ht₂.sub (hs₂.mono (h.mono ht)))

omit [IsProbabilityMeasure μ] in
theorem two (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    MemLp (squareStep M Q s t) 2 μ := by
  refine h.bound.mono ((h.known hs ht hr).mono (h.le t)).aestronglyMeasurable ?_
  filter_upwards [h.control] with w hw
  obtain ⟨ha,hb⟩ := hw s t hs ht hr
  rw [Real.norm_eq_abs,squareStep,Real.norm_eq_abs,abs_le]
  have hu := le_abs_self (B w)
  constructor <;> linarith [sq_nonneg (M t w-M s w)]

def costs (μ : Measure Ω) (M Q : ℝ → Ω → ℝ) (τ : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, second μ (squareStep M Q (τ k) (τ (k+1)))

def total (M Q : ℝ → Ω → ℝ) (τ : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, squareStep M Q (τ k) (τ (k+1))

omit [IsProbabilityMeasure μ] in
theorem total_l2 (hm : Mesh τ n δ) : MemLp (total M Q τ n) 2 μ :=
  memLp_finsetSum' _ fun k hk => h.two (hm.nonnegative k) (hm.order k)
    (hm.end_le (Finset.mem_range.mp hk))

theorem total_second (hm : Mesh τ n δ) : second μ (total M Q τ n) = costs μ M Q τ n := by
  have hi (k) (hk : k < n) := h.two (hm.nonnegative k) (hm.order k) (hm.end_le hk)
  refine serial hi ?_
  intro k hk i hl
  have he := hl.trans hk
  exact orthogonal (h.le _) ((h.known (hm.nonnegative i) (hm.order i)
    (hm.end_le he)).mono (h.mono (hm.mono (Nat.succ_le_of_lt hl))))
    (hi i he) (hi k hk)
    (h.variance (hm.nonnegative k) (hm.order k) (hm.end_le hk) (hm.intervals k hk).1)

end Characteristics

end RegularCapacity.Step
end

/-!
# A pathwise bound for the centered realized variance
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step.Characteristics

open MeasureTheory Filter Topology Set
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : ℝ → MeasurableSpace Ω} {M Q : ℝ → Ω → ℝ} {s t : ℝ}
variable {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}
open GaussianPath (Mesh)
variable {B : Ω → ℝ} (h : Characteristics μ m M Q B)

def fluctuation (M Q : ℝ → Ω → ℝ) (τ : ℕ → ℝ) (n : ℕ) (w : Ω) :=
  max 0 (2*(∑ k ∈ Finset.range n, squareStep M Q (τ k) (τ (k+1)) w ^ 2) -
    (total M Q τ n w)^2)

omit [IsProbabilityMeasure μ] m₀ in
theorem fluctuation_le {w : Ω} {b : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ Q (τ n) w-Q (τ 0) w)
    (hi : ∀ k < n, 0 ≤ Q (τ (k+1)) w - Q (τ k) w ∧
      (M (τ (k+1)) w-M (τ k) w)^2+(Q (τ (k+1)) w-Q (τ k) w) ≤ b) :
    fluctuation M Q τ n w ≤ b^2 + 4*b*(Q (τ n) w - Q (τ 0) w) := by
  let r := fun k => squareStep M Q (τ k) (τ (k+1)) w
  let d := fun k => Q (τ k) w
  have he (k : ℕ) (hk : k ∈ Finset.range n) :
      r k ^ 2 ≤ b * (r k + 2*(d (k+1)-d k)) := by
    obtain ⟨hu,hv⟩ := hi k (Finset.mem_range.mp hk)
    let a := (M (τ (k+1)) w-M (τ k) w)^2
    have hn : 0 ≤ a := sq_nonneg _
    have hh : a+(d (k+1)-d k) ≤ b := hv
    have hz : 0 ≤ d (k+1)-d k := hu
    change (a - (d (k+1)-d k))^2 ≤ b*((a-(d (k+1)-d k))+2*(d (k+1)-d k))
    linarith only [mul_le_mul_of_nonneg_right hh (add_nonneg hn hz),mul_nonneg hn hz]
  have hx := Finset.sum_le_sum he
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_range_sub d] at hx
  apply max_le (by positivity)
  simp only [total,Finset.sum_apply]
  change 2*(∑ k ∈ Finset.range n, r k ^ 2) - (∑ k ∈ Finset.range n, r k)^2 ≤ b^2+4*b*(d n-d 0)
  linarith only [hx,sq_nonneg ((∑ k ∈ Finset.range n, r k)-b)]

include h
omit [IsProbabilityMeasure μ] in
theorem fluctuation_bound (hm : Mesh τ n δ) :
    ∀ᵐ w ∂μ, ‖fluctuation M Q τ n w‖ ≤ 5*B w^2 := by
  filter_upwards [h.control] with w hw
  obtain ⟨ha,hb⟩ := hw _ _ hm.first (hm.mono (Nat.zero_le n)) hm.last
  have hh : Q (τ n) w - Q (τ 0) w ≤ B w := (le_add_of_nonneg_left (sq_nonneg _)).trans hb
  rw [Real.norm_of_nonneg (show 0 ≤ fluctuation M Q τ n w from le_max_left _ _)]
  refine (fluctuation_le (ha.trans hh) ha
    (fun k hk => hw _ _ (hm.nonnegative k) (hm.order k) (hm.end_le hk))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hh (ha.trans hh)]

end RegularCapacity.Step.Characteristics
end

/-!
# Vanishing of the positive part by pathwise uniform continuity
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step.Characteristics

open MeasureTheory Filter Topology Set
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : ℝ → MeasurableSpace Ω} {M Q : ℝ → Ω → ℝ} {s t : ℝ}
variable {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}
open GaussianPath (Mesh)
variable {B : Ω → ℝ} (h : Characteristics μ m M Q B)
variable {clock : ℕ → ℕ → ℝ} {count : ℕ → ℕ} {width : ℕ → ℝ}

include h

omit [IsProbabilityMeasure μ] in
theorem fluctuation_zero (hm : ∀ k, Mesh (clock k) (count k) (width k))
    (hd : Tendsto width atTop (𝓝 0)) :
    ∀ᵐ w ∂μ, Tendsto (fun k => fluctuation M Q (clock k) (count k) w) atTop (𝓝 0) := by
  filter_upwards [h.control] with w hw
  obtain ⟨hM,hQ⟩ := h.paths w
  have hc := isCompact_Icc.uniformContinuousOn_of_continuous hM
  have hq := isCompact_Icc.uniformContinuousOn_of_continuous hQ
  have hp : 0 ≤ B w := by
    have hv := (hw 0 0 le_rfl le_rfl zero_le_one).2
    simpa using hv
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∃ b : ℝ, 0 < b ∧ (b^2+b)^2+4*(b^2+b)*B w < ε := by
    have h₀ : Continuous (fun b : ℝ => (b^2+b)^2+4*(b^2+b)*B w) := by fun_prop
    have hv := (h₀.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
      (gt_mem_nhds (a := ε) (by simpa using hε))
    exact (Eventually.and (eventually_mem_set.mpr self_mem_nhdsWithin) hv).exists
  obtain ⟨b,hb,hεb⟩ := he
  obtain ⟨a,ha,h₁⟩ := Metric.uniformContinuousOn_iff.mp hc b hb
  obtain ⟨c,hc,h₂⟩ := Metric.uniformContinuousOn_iff.mp hq b hb
  filter_upwards [hd.eventually (gt_mem_nhds (lt_min ha hc))] with k hk
  let u := clock k
  have h₀ := hm k
  have hi (l) (hl : l < count k) :
      0 ≤ Q (u (l+1)) w - Q (u l) w ∧
      (M (u (l+1)) w - M (u l) w)^2 + (Q (u (l+1)) w - Q (u l) w) ≤ b^2+b := by
    have hL : u l ∈ Icc (0:ℝ) 1 := ⟨h₀.nonnegative l,(h₀.intervals l hl).1.le⟩
    have hR : u (l+1) ∈ Icc (0:ℝ) 1 := ⟨h₀.nonnegative _,h₀.end_le hl⟩
    have ht : dist (u (l+1)) (u l) < min a c := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 (h₀.order l))]
      exact (h₀.intervals l hl).2.trans_lt hk
    have hf := h₁ _ hR _ hL (ht.trans_le (min_le_left _ _))
    have hg := h₂ _ hR _ hL (ht.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at hf hg
    refine ⟨(hw _ _ hL.1 (h₀.order l) hR.2).1,add_le_add ?_ ((abs_lt.mp hg).2.le)⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hf.le 2
  obtain ⟨ha',hb'⟩ := hw _ _ h₀.first (h₀.mono (Nat.zero_le (count k))) h₀.last
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ fluctuation M Q (clock k) (count k) w from
    le_max_left _ _)]
  refine (fluctuation_le (by positivity : 0 ≤ b^2+b) ha' hi).trans_lt (lt_of_le_of_lt ?_ hεb)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (sq_nonneg _)).trans hb') (by positivity))

end RegularCapacity.Step.Characteristics
end

/-!
# Mean square convergence of the realized quadratic increments
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step.Characteristics

open MeasureTheory Filter Topology Set
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : ℝ → MeasurableSpace Ω} {M Q : ℝ → Ω → ℝ} {s t : ℝ}
variable {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}
open GaussianPath (Mesh)
variable {B : Ω → ℝ} (h : Characteristics μ m M Q B)
variable {clock : ℕ → ℕ → ℝ} {count : ℕ → ℕ} {width : ℕ → ℝ}

include h

omit [IsProbabilityMeasure μ] in
theorem fluctuation_integrable (hm : Mesh τ n δ) :
    Integrable (fluctuation M Q τ n) μ := by
  have hi (k) (hk : k ∈ Finset.range n) := (h.two (hm.nonnegative k)
    (hm.order k) (hm.end_le (Finset.mem_range.mp hk))).integrable_sq
  refine (h.bound.integrable_sq.const_mul 5).mono' ?_ (h.fluctuation_bound hm)
  exact aestronglyMeasurable_const.sup ((((integrable_finsetSum _ hi).const_mul 2).sub
    (h.total_l2 hm).integrable_sq).aestronglyMeasurable)

theorem costs_le (hm : Mesh τ n δ) :
    costs μ M Q τ n ≤ ∫ w, fluctuation M Q τ n w ∂μ := by
  have hi (k) (hk : k ∈ Finset.range n) := (h.two (hm.nonnegative k)
    (hm.order k) (hm.end_le (Finset.mem_range.mp hk))).integrable_sq
  have ha := (integrable_finsetSum _ hi).const_mul (2:ℝ)
  have hb := (h.total_l2 hm).integrable_sq
  have hv := integral_mono (ha.sub hb) (h.fluctuation_integrable hm) (fun _ => le_max_right _ _)
  rw [integral_sub' ha hb,integral_const_mul,integral_finsetSum _ hi] at hv
  change 2*costs μ M Q τ n - second μ (total M Q τ n) ≤ _ at hv
  rw [h.total_second hm] at hv
  linarith only [hv]

theorem costs_zero (hm : ∀ k, Mesh (clock k) (count k) (width k))
    (hd : Tendsto width atTop (𝓝 0)) :
    Tendsto (fun k => costs μ M Q (clock k) (count k)) atTop (𝓝 0) := by
  have ht := tendsto_integral_of_dominated_convergence (fun w => 5*B w^2)
    (fun k => (h.fluctuation_integrable (hm k)).aestronglyMeasurable)
    (h.bound.integrable_sq.const_mul 5) (fun k => h.fluctuation_bound (hm k))
    (f := fun _ => 0) (h.fluctuation_zero hm hd)
  rw [integral_zero] at ht
  exact squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => second_nonneg _)
    (fun k => h.costs_le (hm k)) ht

end RegularCapacity.Step.Characteristics
end

/-!
# Convergence after testing by bounded predictable coefficients
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step.Characteristics

open MeasureTheory Filter Topology Set
variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : ℝ → MeasurableSpace Ω} {M Q : ℝ → Ω → ℝ} {s t : ℝ}
variable {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}
open GaussianPath (Mesh)
variable {B : Ω → ℝ} (h : Characteristics μ m M Q B)
variable {clock : ℕ → ℕ → ℝ} {count : ℕ → ℕ} {width : ℕ → ℝ}

variable {L : ℝ} {x : ℕ → Ω → ℝ}

def weighted (M Q : ℝ → Ω → ℝ) (τ : ℕ → ℝ) (n : ℕ) (x : ℕ → Ω → ℝ) :=
  ∑ k ∈ Finset.range n, x k * squareStep M Q (τ k) (τ (k+1))

include h

theorem weighted_cost (hm : Mesh τ n δ)
    (hx : ∀ k < n, StronglyMeasurable[m (τ k)] (x k))
    (hb : ∀ k < n, ∀ w, ‖x k w‖ ≤ L) :
    MemLp (weighted M Q τ n x) 2 μ ∧
    second μ (weighted M Q τ n x) ≤ L^2 * costs μ M Q τ n := by
  have hi (k) (hk : k < n) := h.two (hm.nonnegative k) (hm.order k) (hm.end_le hk)
  have hm' (k) (hk : k < n) : MemLp (x k) ⊤ μ :=
    MemLp.of_bound ((hx k hk).mono (h.le _)).aestronglyMeasurable L (.of_forall (hb k hk))
  let D := fun k => x k * squareStep M Q (τ k) (τ (k+1))
  have hh (k) (hk : k < n) : MemLp (D k) 2 μ := (hm' k hk).mul (hi k hk)
  have ho (k) (hk : k < n) (l) (hl : l < k) : pair μ (D l) (D k) = 0 := by
    have ha := hl.trans hk
    refine orthogonal (h.le (τ k)) ?_ (hh l ha) (hh k hk) ?_
    · exact ((hx l ha).mono (h.mono (hm.mono hl.le))).mul
        ((h.known (hm.nonnegative l) (hm.order l) (hm.end_le ha)).mono
          (h.mono (hm.mono (Nat.succ_le_of_lt hl))))
    exact times_zero (hx k hk) ((hi k hk).integrable one_le_two) ((hh k hk).integrable one_le_two)
      (h.variance (hm.nonnegative k) (hm.order k) (hm.end_le hk) (hm.intervals k hk).1)
  refine ⟨memLp_finsetSum' _ (fun k hk => hh k (Finset.mem_range.mp hk)),?_⟩
  rw [weighted,serial hh ho,costs,Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  unfold D
  rw [mul_comm]
  exact bounded_mul (hi k (Finset.mem_range.mp hk)) (hb k (Finset.mem_range.mp hk))

theorem weighted_zero (hm : ∀ k, Mesh (clock k) (count k) (width k))
    (hd : Tendsto width atTop (𝓝 0))
    {y : ℕ → ℕ → Ω → ℝ}
    (hx : ∀ k l, l < count k → StronglyMeasurable[m (clock k l)] (y k l))
    (hb : ∀ k l, l < count k → ∀ w, ‖y k l w‖ ≤ L) :
    Tendsto (fun k => second μ (weighted M Q (clock k) (count k) (y k))) atTop (𝓝 0) := by
  have hi := (h.costs_zero hm hd).const_mul (L^2)
  rw [mul_zero] at hi
  exact squeeze_zero (fun _ => second_nonneg _) (fun k => (h.weighted_cost (hm k) (hx k) (hb k)).2) hi

theorem realized (hm : ∀ k, Mesh (clock k) (count k) (width k))
    (hd : Tendsto width atTop (𝓝 0)) :
    Tendsto (fun k => second μ (fun w =>
      (∑ l ∈ Finset.range (count k), (M (clock k (l+1)) w-M (clock k l) w)^2) -
        (Q (clock k (count k)) w - Q (clock k 0) w))) atTop (𝓝 0) := by
  refine (h.costs_zero hm hd).congr fun k => ?_
  rw [← h.total_second (hm k)]
  congr 1
  ext w
  simp only [total,Finset.sum_apply,squareStep,Finset.sum_sub_distrib]
  rw [← Finset.sum_sub_distrib (s := Finset.range (count k)) (f := fun l => Q (clock k (l+1)) w),Finset.sum_range_sub (fun l => Q (clock k l) w)]

end RegularCapacity.Step.Characteristics
end

/-!
# Continuous primitives and interval increments
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Step

open MeasureTheory Filter Topology Set
variable {s t : ℝ} {τ : ℕ → ℝ} {n : ℕ} {f : ℝ → ℝ}

def primitive (f : ℝ → ℝ) (s : ℝ) := ∫ v in Ioo 0 s, f v

theorem primitive_cont (hi : IntegrableOn f (Ioo 0 1)) :
    ContinuousOn (primitive f) (Icc 0 1) := by
  have hh := intervalIntegral.continuousOn_primitive
    (hi.congr_set_ae (Ioo_ae_eq_Icc (μ := volume)).symm)
  exact hh.congr (fun _ _ => setIntegral_congr_set Ioo_ae_eq_Ioc)

theorem primitive_increment (hi : IntegrableOn f (Ioo 0 1)) (hs : 0 ≤ s) (ht : s ≤ t)
    (hr : t ≤ 1) : primitive f t - primitive f s = ∫ v in Ioo s t, f v := by
  have hi' {a b : ℝ} (h₁ : 0 ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ 1) :
      IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h₂).mpr
      (hi.mono_set fun _ hu => ⟨h₁.trans_lt hu.1,hu.2.trans_le h₃⟩)
  have hh := intervalIntegral.integral_add_adjacent_intervals (hi' le_rfl hs (ht.trans hr))
    (hi' hs ht hr)
  rw [intervalIntegral.integral_of_le hs,intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le (hs.trans ht),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc,← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hh
  unfold primitive
  rw [← hh,add_sub_cancel_left]

theorem integral_cap {C : ℝ} (ht : s ≤ t) (hf : ∀ v ∈ Ioo s t, ‖f v‖ ≤ C) :
    ‖∫ v in Ioo s t, f v‖ ≤ C * (t-s) := by
  refine (norm_integral_le_of_norm_le_const (C := C) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    exact hf v hv
  simp [Real.volume_real_Ioo,max_eq_left (sub_nonneg.2 ht)]

end RegularCapacity.Step
end
