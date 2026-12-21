import RegularCapacity.GaussianPath.Raw
import RegularCapacity.Step.Four
import RegularCapacity.Step.Cross

/-!
# The unbounded design coordinate as a predictable weight
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable (j : Fin e.cols)
variable (p : Index e)

theorem raw_power (s : ℝ) : MemLp (fun w => raw e p s w ^ 4) 2 (law e) := by
  have h : MemLp (raw e p s) 8 (law e) :=
    (raw_law e p s).hasGaussianLaw.memLp (by norm_num)
  have hp : ENNReal.HolderTriple 8 8 4 := by
    constructor
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have hv : MemLp (raw e p s * raw e p s) 4 (law e) := h.mul h
  have he : (fun w => (raw e p s * raw e p s) w ^ 2) = fun w => raw e p s w ^ 4 := by
    ext w
    simp only [Pi.mul_apply]
    ring
  exact he ▸ sq_four hv

def weightError (s t : ℝ) := raw e p s * err e j s t

theorem weight_l2 (hs : 0 ≤ s) (ht : s ≤ t) (hu : s < 1) :
    MemLp (weightError e j p s t) 2 (law e) :=
  mul_four (raw_l4 e p s) (err_l4 e j hs ht hu)

theorem weight_zero (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) :
    (law e)[weightError e j p s t | info e s] =ᵐ[law e] 0 :=
  times_zero (raw_known e p s) ((err_l2 e j hs ht hu).integrable one_le_two)
    ((weight_l2 e j p hs ht hu).integrable one_le_two) (err_zero e j hs ht hr hu)

theorem weight_known (hs : 0 ≤ s) (ht : s ≤ t) (hu : s < 1) :
    StronglyMeasurable[info e t] (weightError e j p s t) :=
  ((raw_known e p s).mono (info_mono e ht)).mul (err_known e j hs ht hu)

theorem weight_cost (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) (r : ℝ) :
    2*r*second (law e) (weightError e j p s t) ≤
      (t-s) * (r^2 * (e.L^2 * normalFourth)) + second (law e) (err e j s t) := by
  refine (weighted (r := r) (info_le e s) (raw_known e p s) (raw_l4 e p s) (raw_power e p s)
    (err_l4 e j hs ht hu) (cond_error e j hs ht hr hu)).trans ?_
  have hv := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (raw_fourth e p hs hu.le)
      (mul_nonneg (sub_nonneg.2 ht) (sq_nonneg e.L))) (sq_nonneg r)
  exact add_le_add_left (hv.trans (le_of_eq (by ring))) _

end RegularCapacity.GaussianPath
end

/-!
# Centering the mixed increment at the left endpoint drift
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable (j : Fin e.cols)
variable (p : Index e)

theorem increment_cost (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) :
    second (law e) (X e j t - X e j s) ≤ (t-s)*e.L^2 := by
  have he := transfer (info_le e s) (X := X e j s) (Y := X e j t)
    (adapted e s j).stronglyMeasurable ((X_l2 e j t).integrable one_le_two)
    ((X_l2 e j s).integrable_mul (X_l2 e j t))
    (show (law e)[X e j t | info e s] =ᵐ[law e] X e j s from
      tower e ⟨hs,hu.le⟩ ⟨hs.trans ht,hr⟩ ht j)
  rw [minus (X_l2 e j t) (X_l2 e j s),swap,he,self,
    show ∀ a b : ℝ, a-2*b+b = a-b by intros; ring]
  exact (gain_closed e j hs ht hr hu).trans
    (mul_le_mul_of_nonneg_left (slopeEnergy_le e j t) (sub_nonneg.2 ht))

def driftStep (s t : ℝ) := (t-s) • U e j s p

def crossError (s t : ℝ) :=
  dW e s t p * (X e j t-X e j s) - driftStep e j p s t

theorem drift_known (hs : 0 ≤ s) (hu : s < 1) (t : ℝ) :
    StronglyMeasurable[info e s] (driftStep e j p s t) :=
  (slope_adapted e ⟨hs,hu.le⟩ j p).const_smul _

theorem drift_l2 (hu : s < 1) (t : ℝ) : MemLp (driftStep e j p s t) 2 (law e) :=
  (U_l2 e j hu p).const_smul _

theorem mixed_l2 (hs : 0 ≤ s) (ht : s ≤ t) :
    MemLp (dW e s t p * (X e j t-X e j s)) 2 (law e) :=
  (dW_l2 e hs ht p).mul ((X_top e j t).sub (X_top e j s))

theorem cross_l2 (hs : 0 ≤ s) (ht : s ≤ t) (hu : s < 1) :
    MemLp (crossError e j p s t) 2 (law e) :=
  (mixed_l2 e j p hs ht).sub (drift_l2 e j p hu t)

theorem cross_zero (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) :
    (law e)[crossError e j p s t | info e s] =ᵐ[law e] 0 :=
  minus_zero ((mixed_l2 e j p hs ht).integrable one_le_two)
    ((drift_l2 e j p hu t).integrable one_le_two) (cross_response e j p hs ht hr)
    (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (info_le e s) (drift_known e j p hs hu t)
      ((drift_l2 e j p hu t).integrable one_le_two)))

theorem cross_known (hs : 0 ≤ s) (ht : s ≤ t) (hu : s < 1) :
    StronglyMeasurable[info e t] (crossError e j p s t) :=
  ((dW_known e ht p).stronglyMeasurable.mul ((adapted e t j).stronglyMeasurable.sub
    ((adapted e s j).stronglyMeasurable.mono (info_mono e ht)))).sub
      ((drift_known e j p hs hu t).mono (info_mono e ht))

theorem cross_cost (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) {r : ℝ} (hh : 0 ≤ r)
    (hw : t-s ≤ r^2) : 2*r*second (law e) (crossError e j p s t) ≤
      (t-s)*(r^2 * normalFourth + 4*(r^2*e.L^2)) := by
  have hi := center_price (info_le e s) (mixed_l2 e j p hs ht) (drift_l2 e j p hu t)
    (drift_known e j p hs hu t) (cross_response e j p hs ht hr)
  refine (mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*r by positivity)).trans ?_
  rcases ht.eq_or_lt with h|h
  · subst t
    simp [second]
  have hb (w) : ‖(X e j t - X e j s) w‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (bounded e t w j) (bounded e s w j)).trans (by norm_num))
  refine (crossed (sub_pos.2 h) hh (dW_law e hs ht p) ((X_l2 e j t).sub (X_l2 e j s))
    hb).trans ?_
  gcongr
  exact (increment_cost e j hs ht hr hu).trans (mul_le_mul_of_nonneg_right hw (sq_nonneg _))

end RegularCapacity.GaussianPath
end

/-!
# A compensated elementary sum for a coordinate product
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable (j : Fin e.cols)
variable (p : Index e)
variable {τ : ℕ → ℝ} {n : ℕ} {r : ℝ}

def prodValue (s : ℝ) := raw e p s * X e j s
def prodNoise (s t : ℝ) := raw e p s * approx e j s t + X e j s * dW e s t p
def prodError (s t : ℝ) := weightError e j p s t + crossError e j p s t

theorem prod_identity (s t : ℝ) :
    prodError e j p s t = prodValue e j p t - prodValue e j p s -
      (prodNoise e j p s t + driftStep e j p s t) := by
  unfold prodError weightError crossError prodValue prodNoise err
  rw [← raw_diff]
  ring

theorem prod_l2 (hs : 0 ≤ s) (ht : s ≤ t) (hu : s < 1) :
    MemLp (prodError e j p s t) 2 (law e) :=
  (weight_l2 e j p hs ht hu).add (cross_l2 e j p hs ht hu)

theorem prod_known (hs : 0 ≤ s) (ht : s ≤ t) (hu : s < 1) :
    StronglyMeasurable[info e t] (prodError e j p s t) :=
  (weight_known e j p hs ht hu).add (cross_known e j p hs ht hu)

theorem prod_zero (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) :
    (law e)[prodError e j p s t | info e s] =ᵐ[law e] 0 := by
  refine (condExp_add ((weight_l2 e j p hs ht hu).integrable one_le_two)
    ((cross_l2 e j p hs ht hu).integrable one_le_two) _).trans ?_
  filter_upwards [weight_zero e j p hs ht hr hu,cross_zero e j p hs ht hr hu] with w hw hv
  simp [hw,hv]

def prodConstant := e.L^2 * normalFourth + normalFourth + 4*e.L^2

theorem prodConstant_nonneg : 0 ≤ prodConstant e := by
  have := normalFourth_nonneg
  unfold prodConstant
  positivity

theorem prod_cost (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) (hh : 0 ≤ r)
    (hw : t-s ≤ r^2) : r*second (law e) (prodError e j p s t) ≤
      (t-s)*(r^2 * prodConstant e) + r^2*(slopeEnergy e j t - slopeEnergy e j s) := by
  have hi := second_add (weight_l2 e j p hs ht hu) (cross_l2 e j p hs ht hu)
  refine (mul_le_mul_of_nonneg_left hi hh).trans ?_
  have he := (estimate e j hs ht hr hu).trans (mul_le_mul_of_nonneg_right hw
    (sub_nonneg.2 (increasing e j ⟨hs,hu.le⟩ ⟨hs.trans ht,hr⟩ ht)))
  have ha := weight_cost e j p hs ht hr hu r
  have hb := cross_cost e j p hs ht hr hu hh hw
  unfold prodConstant
  linarith only [ha,hb,he]

end RegularCapacity.GaussianPath
end

/-!
# The product formula on deterministic meshes through the final time
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable (j : Fin e.cols)
variable (p : Index e)
variable {τ : ℕ → ℝ} {n : ℕ} {r : ℝ}

def noiseSum (τ : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, prodNoise e j p (τ k) (τ (k+1))
def driftSum (τ : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, driftStep e j p (τ k) (τ (k+1))

theorem prod_sum (h : Mesh τ n (r^2)) (hr : 0 < r) :
    second (law e) (prodValue e j p (τ n) - prodValue e j p (τ 0) -
      (noiseSum e j p τ n + driftSum e j p τ n)) ≤ r * (prodConstant e + e.L^2) := by
  let D := fun k => prodError e j p (τ k) (τ (k+1))
  have hD : ∑ k ∈ Finset.range n, D k = prodValue e j p (τ n) - prodValue e j p (τ 0) -
      (noiseSum e j p τ n + driftSum e j p τ n) := by
    simp only [D,prod_identity,Finset.sum_sub_distrib,← Finset.sum_add_distrib,noiseSum,driftSum]
    rw [← Finset.sum_sub_distrib,Finset.sum_range_sub (fun k => prodValue e j p (τ k))]
  have hi (i : ℕ) (h₀ : i < n) := prod_l2 e j p (h.nonnegative i) (h.order i) (h.intervals i h₀).1
  have ho (k : ℕ) (hk : k < n) (i : ℕ) (hi' : i < k) : pair (law e) (D i) (D k) = 0 := by
    have hs := hi'.trans hk
    exact Step.orthogonal (info_le e (τ k))
      ((prod_known e j p (h.nonnegative i) (h.order i) (h.intervals i hs).1).mono
        (info_mono e (h.mono (Nat.succ_le_of_lt hi')))) (hi i hs) (hi k hk)
      (prod_zero e j p (h.nonnegative k) (h.order k) (h.end_le hk) (h.intervals k hk).1)
  rw [← hD,serial hi ho]
  apply le_of_mul_le_mul_left _ hr
  rw [Finset.mul_sum]
  let F (k : ℕ) := slopeEnergy e j (τ k)
  have hb (k : ℕ) (hk : k ∈ Finset.range n) :
      r * second (law e) (D k) ≤ (τ (k+1)-τ k)*(r^2 * prodConstant e) + r^2*(F (k+1)-F k) := by
    have h₀ := Finset.mem_range.mp hk
    exact prod_cost e j p (h.nonnegative k) (h.order k) (h.end_le h₀)
      (h.intervals k h₀).1 hr.le (h.intervals k h₀).2
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_range_sub τ,Finset.sum_range_sub F]
  have ha := mul_le_of_le_one_left (mul_nonneg (sq_nonneg r) (prodConstant_nonneg e))
    ((sub_le_self _ h.first).trans h.last)
  have hc := mul_le_mul_of_nonneg_left (show F n - F 0 ≤ e.L^2 from
    (sub_le_self _ (slopeEnergy_nonneg e j _)).trans (slopeEnergy_le e j _)) (sq_nonneg r)
  linarith only [ha,hc]

theorem prod_limit {N : ℕ → ℕ} {u : ℕ → ℕ → ℝ} {d : ℕ → ℝ}
    (hm : ∀ k, Mesh (u k) (N k) ((d k)^2)) (ha : ∀ k, u k 0 = 0)
    (hb : ∀ k, u k (N k) = t) (hp : ∀ k, 0 < d k) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun k => second (law e) (prodValue e j p t - prodValue e j p 0 -
      (noiseSum e j p (u k) (N k) + driftSum e j p (u k) (N k)))) atTop (𝓝 0) := by
  have hv := hd.mul_const (prodConstant e + e.L^2)
  rw [zero_mul] at hv
  apply squeeze_zero (fun _ => second_nonneg _) _ hv
  intro k
  simpa only [ha,hb] using prod_sum e j p (hm k) (hp k)

end RegularCapacity.GaussianPath
end
