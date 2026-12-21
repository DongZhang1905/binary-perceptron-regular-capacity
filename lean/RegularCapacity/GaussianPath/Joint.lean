import RegularCapacity.GaussianPath.Weight
import RegularCapacity.Step.Cross

/-!
# Joint measurability and time integrability of the derivative field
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

theorem array_joint : Measurable (Function.uncurry (Y e)) := by
  let := metric e
  exact measurable_uncurry_of_continuous_of_measurable
    (fun w => Motion.Y_cont Canonical.observations w) (obs_meas e)

theorem U_joint : Measurable (fun z : ℝ × Sample e => U e j z.1 p z.2) := by
  let := countable_topology e
  have h := (continuous_const_smul √e.n).measurable.comp (array_joint e)
  simpa only [U,V,base,Function.comp_def,Function.uncurry] using
    (entry_at e j p).comp (measurable_fst.prodMk h)

theorem U_time (hr : t ≤ 1) (s : ℝ) (w : Sample e) :
    MemLp (fun u => U e j u p w) 2 (volume.restrict (Ioo s t)) := by
  refine MemLp.of_bound (V_entry e w j p).aestronglyMeasurable e.L ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact slope_bound e (hu.2.trans_le hr) w j p

def elapsed (s t : ℝ) (w : Sample e) := ∫ u in Ioo s t, U e j u p w

theorem elapsed_l2 (s : ℝ) (hr : t ≤ 1) :
    MemLp (elapsed e j p s t) 2 (law e) := by
  have hm : MemLp (fun z : ℝ × Sample e => U e j z.1 p z.2) 2
      ((volume.restrict (Ioo s t)).prod (law e)) := by
    refine MemLp.of_bound (U_joint e j p).aestronglyMeasurable e.L ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with z hz
    exact slope_bound e (hz.2.trans_le hr) z.2 j p
  have hi := (hm.integrable one_le_two).integral_prod_right
  refine MemLp.of_bound hi.aestronglyMeasurable (e.L * (volume.real (Ioo s t))) ?_
  refine .of_forall fun w => ?_
  unfold elapsed
  refine (norm_integral_le_of_norm_le_const (C := e.L) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact slope_bound e (hu.2.trans_le hr) w j p
  · simp

end RegularCapacity.GaussianPath
end

/-!
# Direct L² control of the accumulated drift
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

def driftCost (s t : ℝ) (w : Sample e) := ∫ u in Ioo s t, (U e j u p w - U e j s p w)^2

theorem drift_cost (hs : 0 ≤ s) (hu : s < 1) (hr : t ≤ 1) :
    Integrable (driftCost e j p s t) (law e) ∧
    (∫ w, driftCost e j p s t w ∂law e) ≤ ∫ u in Ioo s t, density e j s u := by
  let g := fun u w => (U e j u p w - U e j s p w)^2
  have hm : Measurable (Function.uncurry g) := by
    have hp : Measurable (fun z : ℝ × Sample e => U e j s p z.2) :=
      by
        have hh : Measurable (fun z : ℝ × Sample e => (s,z.2)) :=
          measurable_const.prodMk measurable_snd
        simpa only [Function.comp_def] using (U_joint e j p).comp hh
    exact ((U_joint e j p).sub hp).pow_const _
  have hi : Integrable (Function.uncurry g) ((volume.restrict (Ioo s t)).prod (law e)) := by
    refine (integrable_const ((e.L + e.L)^2)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with z hz
    simp only [Function.uncurry,g,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
      (slope_bound e (hz.2.trans_le hr) z.2 j p) (slope_bound e hu z.2 j p))) 2
  refine ⟨hi.integral_prod_right,?_⟩
  change (∫ w, ∫ u in Ioo s t, g u w ∂volume ∂law e) ≤ _
  rw [← integral_integral_swap hi]
  refine integral_mono hi.integral_prod_left (density_int e j hs hr) (fun u => ?_)
  exact Finset.single_le_sum (f := fun i => second (law e) (U e j u i - U e j s i))
    (fun _ _ => second_nonneg _) (Finset.mem_univ p)

theorem drift_sum (h : Mesh τ n (r^2)) :
    second (law e) (elapsed e j p (τ 0) (τ n) - driftSum e j p τ n) ≤ r^2 * e.L^2 := by
  have ha (k : ℕ) (hk : k ∈ Finset.range n) := drift_cost e j p (h.nonnegative k)
    (h.intervals k (Finset.mem_range.mp hk)).1 (h.end_le (Finset.mem_range.mp hk))
  have hi (k : ℕ) (hk : k ∈ Finset.range n) := (ha k hk).1
  have hb (w) : (elapsed e j p (τ 0) (τ n) w - driftSum e j p τ n w)^2 ≤
      ∑ k ∈ Finset.range n, driftCost e j p (τ k) (τ (k+1)) w := by
    simp only [driftSum,Finset.sum_apply,driftStep,Pi.smul_apply,smul_eq_mul]
    exact quadrature (f := fun u => U e j u p w) h.mono ((sub_le_self _ h.first).trans h.last)
      (fun k hk => (U_time e j p (h.end_le hk) (τ k) w).sub (memLp_const _))
      (fun k hk => (U_time e j p (h.end_le hk) (τ k) w).integrable one_le_two)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (integrable_finsetSum _ hi) (.of_forall hb)).trans ?_
  rw [integral_finsetSum _ hi]
  exact (Finset.sum_le_sum (fun k hk => (ha k hk).2)).trans (integrand_error e j h)

end RegularCapacity.GaussianPath
end

/-!
# L² convergence to the product with its time integral removed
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

def compensated (s t : ℝ) :=
  prodValue e j p t - prodValue e j p s - elapsed e j p s t

theorem prodValue_l2 (s : ℝ) : MemLp (prodValue e j p s) 2 (law e) :=
  (raw_l2 e p s).mul (X_top e j s)

theorem compensation_l2 (s : ℝ) (hr : t ≤ 1) :
    MemLp (compensated e j p s t) 2 (law e) :=
  ((prodValue_l2 e j p t).sub (prodValue_l2 e j p s)).sub (elapsed_l2 e j p s hr)

theorem compensated_sum (h : Mesh τ n (r^2)) (hr : 0 < r) :
    second (law e) (compensated e j p (τ 0) (τ n) - noiseSum e j p τ n) ≤
      2 * (r * (prodConstant e + e.L^2) + r^2 * e.L^2) := by
  have h₁ (k) (hk : k ∈ Finset.range n) := prod_l2 e j p (h.nonnegative k) (h.order k)
    (h.intervals k (Finset.mem_range.mp hk)).1
  have h₂ (k) (hk : k ∈ Finset.range n) := drift_l2 e j p
    (h.intervals k (Finset.mem_range.mp hk)).1 (τ (k+1))
  have ha := memLp_finsetSum' _ h₁
  simp only [prod_identity,Finset.sum_sub_distrib,Finset.sum_add_distrib] at ha
  rw [← Finset.sum_sub_distrib,Finset.sum_range_sub (fun k => prodValue e j p (τ k))] at ha
  have hb := (elapsed_l2 e j p (τ 0) h.last).sub (memLp_finsetSum' _ h₂)
  let A := prodValue e j p (τ n) - prodValue e j p (τ 0)
  have he : compensated e j p (τ 0) (τ n) - noiseSum e j p τ n =
      (A - (noiseSum e j p τ n + driftSum e j p τ n)) -
      (elapsed e j p (τ 0) (τ n) - driftSum e j p τ n) := by
    unfold compensated A
    ring
  rw [he]
  exact (second_sub ha hb).trans (mul_le_mul_of_nonneg_left
    (add_le_add (prod_sum e j p h hr) (drift_sum e j p h)) (by norm_num))

theorem compensated_limit {N : ℕ → ℕ} {u : ℕ → ℕ → ℝ} {d : ℕ → ℝ}
    (hm : ∀ k, Mesh (u k) (N k) ((d k)^2)) (ha : ∀ k, u k 0 = s)
    (hb : ∀ k, u k (N k) = t) (hp : ∀ k, 0 < d k) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun k => second (law e) (compensated e j p s t - noiseSum e j p (u k) (N k)))
      atTop (𝓝 0) := by
  have hv := ((hd.mul_const (prodConstant e + e.L^2)).add ((hd.pow 2).mul_const (e.L^2))).const_mul 2
  simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,mul_zero] at hv
  apply squeeze_zero (fun _ => second_nonneg _) _ hv
  intro k
  simpa only [ha,hb] using compensated_sum e j p (hm k) (hp k)

end RegularCapacity.GaussianPath
end
