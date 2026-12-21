import RegularCapacity.GaussianPath.Joint
import RegularCapacity.Step.Cross

/-!
# Predictable coefficients for the compensated product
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
variable (q : Index e)

def prodKernel (t : ℝ) (q : Index e) :=
  raw e p t * U e j t q + if p = q then X e j t else 0

theorem kernel_pulse (s t : ℝ) :
    pulse (prodKernel e j p s) (dW e s t) = prodNoise e j p s t := by
  simp only [pulse,prodKernel,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,mul_assoc,
    prodNoise,approx,Finset.mul_sum]
  simp

theorem U_top (hu : s < 1) : MemLp (U e j s q) ⊤ (law e) :=
  MemLp.of_bound (U_l2 e j hu q).aestronglyMeasurable e.L (.of_forall fun w => slope_bound e hu w j q)

theorem kernel_l2 (hu : s < 1) : MemLp (prodKernel e j p s q) 2 (law e) := by
  unfold prodKernel
  refine ((raw_l2 e p s).mul (U_top e j q hu)).add ?_
  split
  · exact X_l2 e j s
  · exact MemLp.zero

theorem kernel_known (hs : 0 ≤ s) (hu : s < 1) :
    StronglyMeasurable[info e s] (prodKernel e j p s q) := by
  refine ((raw_known e p s).mul (slope_adapted e ⟨hs,hu.le⟩ j q)).add ?_
  split
  · exact (adapted e s j).stronglyMeasurable
  · exact stronglyMeasurable_const

theorem kernel_joint :
    Measurable (fun z : ℝ × Sample e => prodKernel e j p z.1 q z.2) := by
  have hr : Measurable (fun z : ℝ × Sample e => raw e p z.1 z.2) :=
    (coord_cont e p).measurable.comp (array_joint e)
  have hx : Measurable (Function.uncurry (X e j)) :=
    measurable_uncurry_of_continuous_of_measurable (fun w => continuous e w j)
      (fun u => (adapted e u j).mono (info_le e u) le_rfl)
  by_cases he : p = q
  · simp only [prodKernel,ite_eq_left he,Pi.add_apply]
    exact (hr.mul (U_joint e j q)).add hx
  · simp only [prodKernel,ite_eq_right he,add_zero]
    exact hr.mul (U_joint e j q)

end RegularCapacity.GaussianPath
end

/-!
# Time regularity in mean square of the product integrand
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
variable (q : Index e)

theorem change_U (hs : 0 ≤ s) (ht : s ≤ t) (hu : t < 1) (r : ℝ) :
    2*r*second (law e) (raw e p s * (U e j t q - U e j s q)) ≤
      r^2 * ((e.L+e.L)^2 * normalFourth) + (slopeEnergy e j t - slopeEnergy e j s) := by
  have hi := ht.trans_lt hu
  have hz : MemLp (U e j t q - U e j s q) 4 (law e) :=
    ((U_top e j q hu).sub (U_top e j q hi)).mono_exponent le_top
  have hb (w) : ‖(U e j t q - U e j s q) w‖ ≤ e.L+e.L :=
    (norm_sub_le _ _).trans (add_le_add (slope_bound e hu w j q) (slope_bound e hi w j q))
  have hv := bounded_cond (info_le e s) ((U_l2 e j hu q).sub (U_l2 e j hi q)) hb
  refine (weighted (r := r) (info_le e s) (raw_known e p s) (raw_l4 e p s)
    (raw_power e p s) hz hv).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (raw_fourth e p hs hi.le)
      (sq_nonneg _)) (sq_nonneg _)
  · rw [← density_eq e j hs ht hu]
    exact Finset.single_le_sum (f := fun i => second (law e) (U e j t i - U e j s i))
      (fun _ _ => second_nonneg _) (Finset.mem_univ q)

theorem change_raw (hs : 0 ≤ s) (ht : s ≤ t) (hu : t < 1) :
    second (law e) (dW e s t p * U e j t q) ≤ e.L^2*(t-s) := by
  refine (bounded_mul (dW_l2 e hs ht p) (Y := U e j t q)
    (fun w => slope_bound e hu w j q)).trans ?_
  rw [← Step.self,Step.pair,dW_cross e hs ht,ite_eq_left rfl]

theorem change_direct (hs : 0 ≤ s) (ht : s ≤ t) (hu : t < 1) :
    second (law e) (if p = q then X e j t-X e j s else 0) ≤ e.L^2*(t-s) := by
  split
  · rw [mul_comm]
    exact increment_cost e j hs ht hu.le (ht.trans_lt hu)
  · have := sub_nonneg.2 ht
    simp only [second,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),integral_zero]
    positivity

def kernelConstant := 6*e.L^2 + 2*((e.L+e.L)^2 * normalFourth)

theorem kernelConstant_nonneg : 0 ≤ kernelConstant e := by
  have := normalFourth_nonneg
  unfold kernelConstant
  positivity

def kernelGap (s t : ℝ) := second (law e) (prodKernel e j p t q - prodKernel e j p s q)

theorem kernel_cost (hs : 0 ≤ s) (ht : s ≤ t) (hu : t < 1) (hh : 0 ≤ r)
    (hw : t-s ≤ r^2) (hl : r ≤ 1) :
    r * kernelGap e j p q s t ≤
      r^2 * kernelConstant e + 2*(slopeEnergy e j t - slopeEnergy e j s) := by
  have h₀ := ht.trans_lt hu
  let A := dW e s t p * U e j t q
  let B := raw e p s * (U e j t q-U e j s q)
  let C := if p = q then X e j t-X e j s else 0
  have ha : MemLp A 2 (law e) := (dW_l2 e hs ht p).mul (U_top e j q hu)
  have hb : MemLp B 2 (law e) := (raw_l2 e p s).mul ((U_top e j q hu).sub (U_top e j q h₀))
  have hc : MemLp C 2 (law e) := by
    unfold C
    split
    · exact (X_l2 e j t).sub (X_l2 e j s)
    · exact MemLp.zero
  have he : prodKernel e j p t q - prodKernel e j p s q = A+B+C := by
    unfold prodKernel A B C
    rw [← raw_diff]
    split <;> ring
  have h₁ : r * second (law e) A ≤ e.L^2 * r^2 :=
    (mul_le_of_le_one_left (second_nonneg _) hl).trans
      ((change_raw e j p q hs ht hu).trans (mul_le_mul_of_nonneg_left hw (sq_nonneg _)))
  have h₂ : r * second (law e) C ≤ e.L^2 * r^2 :=
    (mul_le_of_le_one_left (second_nonneg _) hl).trans
      ((change_direct e j p q hs ht hu).trans (mul_le_mul_of_nonneg_left hw (sq_nonneg _)))
  have h₃ := change_U e j p q hs ht hu r
  unfold kernelGap kernelConstant
  rw [he]
  have hv := mul_le_mul_of_nonneg_left (second_add (ha.add hb) hc) hh
  have hz := mul_le_mul_of_nonneg_left (second_add ha hb) hh
  change 2*r*second (law e) B ≤ _ at h₃
  linarith only [h₁,h₂,h₃,hv,hz]

end RegularCapacity.GaussianPath
end

/-!
# The elementary coefficient converges in time-space L²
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
variable (q : Index e)

theorem kernel_gap_meas (s : ℝ) : Measurable (kernelGap e j p q s) := by
  have hm : Measurable (fun z : ℝ × Sample e => (s,z.2)) := measurable_const.prodMk measurable_snd
  have hv := kernel_joint e j p q
  have hh := Bridge.meas_marginal (law e) ((hv.sub (hv.comp hm)).pow_const (2 : ℕ))
  unfold Bridge.marginal at hh
  change Measurable (fun t => kernelGap e j p q s t)
  simpa only [kernelGap,second,Function.comp_def,Pi.sub_apply] using hh

theorem kernel_gap_int (hs : 0 ≤ s) (hr : t ≤ 1) : IntegrableOn (kernelGap e j p q s) (Ioo s t) := by
  refine (integrableOn_const (C := kernelConstant e + 2*e.L^2)
    measure_Ioo_lt_top.ne).mono' (kernel_gap_meas e j p q s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have ht := hu.2.trans_le hr
  have hi := kernel_cost e j p q hs hu.1.le ht zero_le_one (by linarith) le_rfl
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ kernelGap e j p q s u from second_nonneg _)]
  linarith only [hi,slopeEnergy_nonneg e j s,slopeEnergy_le e j u]

theorem kernel_interval (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hh : 0 ≤ r)
    (hw : t-s ≤ r^2) (hl : r ≤ 1) :
    r * (∫ u in Ioo s t, kernelGap e j p q s u) ≤
      (t-s)*(r^2 * kernelConstant e) + r^2 * (2*(slopeEnergy e j t - slopeEnergy e j s)) := by
  let K := r^2 * kernelConstant e + 2*(slopeEnergy e j t - slopeEnergy e j s)
  have hb (u : ℝ) (hu : u ∈ Ioo s t) : r * kernelGap e j p q s u ≤ K := by
    have he := hu.2.trans_le hr
    have h₀ := (sub_le_sub hu.2.le (le_refl s)).trans hw
    have ha := kernel_cost e j p q hs hu.1.le he hh h₀ hl
    have hv := increasing e j ⟨hs.trans hu.1.le,he.le⟩ ⟨hs.trans ht,hr⟩ hu.2.le
    unfold K
    linarith only [ha,hv]
  rw [← integral_const_mul]
  refine (setIntegral_mono_on ((kernel_gap_int e j p q hs hr).const_mul r)
    (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo hb).trans ?_
  rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_nonneg.2 ht),smul_eq_mul]
  have hn := sub_nonneg.2 (increasing e j ⟨hs, ht.trans hr⟩ ⟨hs.trans ht,hr⟩ ht)
  unfold K
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hw (by positivity))

def kernelError (τ : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, ∫ u in Ioo (τ k) (τ (k+1)), kernelGap e j p q (τ k) u

theorem kernel_sum (h : Mesh τ n (r^2)) (hr : 0 < r) (hl : r ≤ 1) :
    kernelError e j p q τ n ≤ r * (kernelConstant e + 2*e.L^2) := by
  apply le_of_mul_le_mul_left _ hr
  rw [kernelError,Finset.mul_sum]
  let F (k : ℕ) := 2*slopeEnergy e j (τ k)
  have hb (k : ℕ) (hk : k ∈ Finset.range n) :
      r * (∫ u in Ioo (τ k) (τ (k+1)), kernelGap e j p q (τ k) u) ≤
        (τ (k+1)-τ k)*(r^2 * kernelConstant e) + r^2*(F (k+1)-F k) := by
    have h₀ := Finset.mem_range.mp hk
    unfold F
    rw [← mul_sub]
    exact kernel_interval e j p q (h.nonnegative k) (h.order k) (h.end_le h₀) hr.le
      (h.intervals k h₀).2 hl
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_range_sub τ,Finset.sum_range_sub F]
  have ha := mul_le_of_le_one_left (mul_nonneg (sq_nonneg r) (kernelConstant_nonneg e))
    ((sub_le_self _ h.first).trans h.last)
  have hc := mul_le_mul_of_nonneg_left (show F n - F 0 ≤ 2*e.L^2 by
    unfold F
    linarith only [slopeEnergy_nonneg e j (τ 0),slopeEnergy_le e j (τ n)]) (sq_nonneg r)
  linarith only [ha,hc]

end RegularCapacity.GaussianPath
end
