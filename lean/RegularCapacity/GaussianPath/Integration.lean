import RegularCapacity.GaussianPath.Freeze
import RegularCapacity.Step.Orthogonal

/-!
# Mean square control through the terminal time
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

theorem power_nonneg (t : ℝ) : 0 ≤ powerSum e j t :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem power_le (ht : t < 1) : powerSum e j t ≤ e.L^2 := by
  have hi (i) (_ : i ∈ Finset.univ) := (U_l2 e j ht i).integrable_sq
  rw [powerSum,← integral_finsetSum _ hi]
  have he (w : Sample e) : (∑ i, U e j t i w ^ 2) ≤ e.L ^ 2 := by
    have hh := slope_control e ht w (Pi.single j 1)
    rw [mulVec_single_one,energy_single,mul_one] at hh
    exact hh
  exact (integral_mono (integrable_finsetSum _ hi) (integrable_const _) he).trans (by simp)

theorem height_cont : Continuous (height e j) := by
  unfold height
  exact continuous_of_dominated (bound := fun _ => 1)
    (fun t => (X_l2 e j t).integrable_sq.aestronglyMeasurable)
    (fun t => Eventually.of_forall fun w => by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (bounded e t w j) 2).trans (by norm_num))
    (integrable_const _) (Eventually.of_forall fun w => (continuous e w j).pow 2)

def slopeEnergy (s : ℝ) := if s < 1 then powerSum e j s else e.L^2

theorem slopeEnergy_le (s : ℝ) : slopeEnergy e j s ≤ e.L^2 := by
  unfold slopeEnergy
  split
  · exact power_le e j ‹_›
  · exact le_rfl

theorem slopeEnergy_nonneg (s : ℝ) : 0 ≤ slopeEnergy e j s := by
  unfold slopeEnergy
  split
  · exact power_nonneg e j _
  · exact sq_nonneg _

theorem gain_closed (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) :
    height e j t - height e j s ≤ (t-s)*slopeEnergy e j t := by
  rcases hr.eq_or_lt with h|h
  · subst t
    rw [slopeEnergy,ite_eq_right (lt_irrefl _)]
    have hc : Continuous (fun z => height e j z - height e j s) :=
      (height_cont e j).sub continuous_const
    have hd : Continuous (fun z : ℝ => (z-s)*e.L^2) := by fun_prop
    apply le_of_tendsto_of_tendsto (hc.continuousWithinAt (s := Iio 1))
      (hd.continuousWithinAt (s := Iio 1))
    filter_upwards [Ioo_mem_nhdsLT hu] with z hz
    exact (gain e j hs hz.1.le hz.2).trans (mul_le_mul_of_nonneg_left
      (power_le e j hz.2) (sub_nonneg.2 hz.1.le))
  · rw [slopeEnergy,ite_eq_left h]
    exact gain e j hs ht h

theorem estimate (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (hu : s < 1) :
    second (law e) (err e j s t) ≤ (t-s)*(slopeEnergy e j t - slopeEnergy e j s) := by
  have h : slopeEnergy e j s = powerSum e j s := ite_eq_left hu
  rw [cost_exact e j hs ht hr hu,h,mul_sub]
  exact sub_le_sub (gain_closed e j hs ht hr hu) le_rfl

theorem increasing : MonotoneOn (slopeEnergy e j) (Icc (0:ℝ) 1) := by
  intro s hs t ht h
  rcases h.eq_or_lt with he|he
  · rw [he]
  have hu := estimate e j hs.1 h ht.2 (he.trans_le ht.2)
  have hn : 0 ≤ second (law e) (err e j s t) := integral_nonneg fun _ => sq_nonneg _
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right (hn.trans hu) (sub_pos.2 he))

end RegularCapacity.GaussianPath
end

/-!
# Uniform mean square error for left endpoint sums on arbitrary deterministic partitions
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
variable {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}

structure Mesh (τ : ℕ → ℝ) (n : ℕ) (δ : ℝ) : Prop where
  first : 0 ≤ τ 0
  mono : Monotone τ
  last : τ n ≤ 1
  width : 0 ≤ δ
  intervals : ∀ k < n, τ k < 1 ∧ τ (k+1) - τ k ≤ δ

theorem Mesh.nonnegative (h : Mesh τ n δ) (k : ℕ) : 0 ≤ τ k :=
  h.first.trans (h.mono (Nat.zero_le k))

theorem Mesh.order (h : Mesh τ n δ) (k : ℕ) : τ k ≤ τ (k+1) :=
  h.mono (Nat.le_succ k)

theorem Mesh.end_le (h : Mesh τ n δ) {k} (hk : k < n) : τ (k+1) ≤ 1 :=
  (h.mono (Nat.succ_le_of_lt hk)).trans h.last

def integralSum (τ : ℕ → ℝ) (n : ℕ) : Sample e → ℝ :=
  ∑ k ∈ Finset.range n, approx e j (τ k) (τ (k+1))

theorem disjoint_error (h : Mesh τ n δ) {k i : ℕ} (hk : k < n) (hi : i < k) :
    Step.pair (law e) (err e j (τ i) (τ (i+1))) (err e j (τ k) (τ (k+1))) = 0 := by
  have h₁ := (h.intervals i (hi.trans hk)).1
  have h₂ := (h.intervals k hk).1
  exact Step.orthogonal (info_le e (τ k))
    ((err_known e j (h.nonnegative i) (h.order i) h₁).mono
      (info_mono e (h.mono (Nat.succ_le_of_lt hi))))
    (err_l2 e j (h.nonnegative i) (h.order i) h₁)
    (err_l2 e j (h.nonnegative k) (h.order k) h₂)
    (err_zero e j (h.nonnegative k) (h.order k) (h.end_le hk) h₂)

theorem sum_error (h : Mesh τ n δ) :
    second (law e) (X e j (τ n) - X e j (τ 0) - integralSum e j τ n) ≤ δ * e.L^2 := by
  let D := fun k => err e j (τ k) (τ (k+1))
  have hD : ∑ k ∈ Finset.range n, D k =
      X e j (τ n) - X e j (τ 0) - integralSum e j τ n := by
    unfold D err integralSum
    rw [Finset.sum_sub_distrib,Finset.sum_range_sub (fun k => X e j (τ k))]
  rw [← hD,serial (fun k hk => err_l2 e j (h.nonnegative k)
    (h.order k) (h.intervals k hk).1) (fun k hk i hi => disjoint_error e j h hk hi)]
  let p (k : ℕ) := slopeEnergy e j (τ k)
  have hb (k : ℕ) (hk : k ∈ Finset.range n) :
      second (law e) (D k) ≤ δ * (p (k+1)-p k) := by
    have h₀ := Finset.mem_range.mp hk
    obtain ⟨ha,hb⟩ := h.intervals k h₀
    exact (estimate e j (h.nonnegative k) (h.order k) (h.end_le h₀) ha).trans
      (mul_le_mul_of_nonneg_right hb (sub_nonneg.2
        (increasing e j ⟨h.nonnegative k,ha.le⟩ ⟨h.nonnegative _,h.end_le h₀⟩ (h.order k))))
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum,Finset.sum_range_sub p]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_self _ (slopeEnergy_nonneg e j _)).trans (slopeEnergy_le e j _)) h.width

end RegularCapacity.GaussianPath
end

/-!
# Mean square approximation of the progressive integrand by elementary processes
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
variable {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}

def density (s t : ℝ) := ∑ i, second (law e) (U e j t i - U e j s i)

theorem density_eq (hs : 0 ≤ s) (ht : s ≤ t) (hr : t < 1) :
    density e j s t = slopeEnergy e j t - slopeEnergy e j s := by
  have hu := ht.trans_lt hr
  rw [slopeEnergy,slopeEnergy,ite_eq_left hr,ite_eq_left hu,powerSum,powerSum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hy := U_l2 e j hr i
  have hx := U_l2 e j hu i
  have hp : (law e)[U e j t i | info e s] =ᵐ[law e] U e j s i := slope_tower e hs ht hr j i
  have hh := transfer (info_le e s) (slope_adapted e ⟨hs,hu.le⟩ j i) (hy.integrable one_le_two)
    (hx.integrable_mul hy) hp
  change second _ _ = second (law e) (U e j t i) - second (law e) (U e j s i)
  rw [minus hy hx,swap]
  change pair (law e) (U e j s i) (U e j t i) = pair (law e) (U e j s i) (U e j s i) at hh
  rw [hh,self]
  ring

theorem density_int (hs : 0 ≤ s) (hr : t ≤ 1) :
    IntegrableOn (density e j s) (Ioo s t) := by
  have h := (increasing e j).integrableOn_isCompact (μ := volume) isCompact_Icc
  have hg : IntegrableOn (slopeEnergy e j) (Ioo s t) :=
    h.mono_set (fun u hu => ⟨hs.trans hu.1.le,hu.2.le.trans hr⟩)
  refine (hg.sub (integrableOn_const (C := slopeEnergy e j s) measure_Ioo_lt_top.ne)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact (density_eq e j hs hu.1.le (hu.2.trans_le hr)).symm

theorem density_interval (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    (∫ u in Ioo s t, density e j s u) ≤ (t-s)*(slopeEnergy e j t - slopeEnergy e j s) := by
  have hm : ∀ u ∈ Ioo s t, density e j s u ≤ slopeEnergy e j t - slopeEnergy e j s := by
    intro u hu
    rw [density_eq e j hs hu.1.le (hu.2.trans_le hr)]
    exact sub_le_sub (increasing e j ⟨hs.trans hu.1.le,hu.2.le.trans hr⟩ ⟨hs.trans ht,hr⟩
      hu.2.le) le_rfl
  refine (setIntegral_mono_on (density_int e j hs hr)
    (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo hm).trans ?_
  rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_nonneg.2 ht),smul_eq_mul]

def integralError (τ : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, ∫ u in Ioo (τ k) (τ (k+1)), density e j (τ k) u

theorem integrand_error (h : Mesh τ n δ) : integralError e j τ n ≤ δ * e.L ^ 2 := by
  let p (k : ℕ) := slopeEnergy e j (τ k)
  have hb (k : ℕ) (hk : k ∈ Finset.range n) :
      (∫ u in Ioo (τ k) (τ (k+1)), density e j (τ k) u) ≤ δ * (p (k+1)-p k) := by
    have h₀ := Finset.mem_range.mp hk
    obtain ⟨ha,hb⟩ := h.intervals k h₀
    exact (density_interval e j (h.nonnegative k) (h.order k) (h.end_le h₀)).trans
      (mul_le_mul_of_nonneg_right hb (sub_nonneg.2
        (increasing e j ⟨h.nonnegative k,ha.le⟩ ⟨h.nonnegative _,h.end_le h₀⟩ (h.order k))))
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum,Finset.sum_range_sub p]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_self _ (slopeEnergy_nonneg e j _)).trans (slopeEnergy_le e j _)) h.width

end RegularCapacity.GaussianPath
end

/-!
# The Gaussian output integral as an L² limit of predictable elementary sums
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
variable {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}

def grid (t : ℝ) (n k : ℕ) : ℝ := (k:ℝ) * (t/((n:ℝ)+1))

theorem grid_end (t : ℝ) (n : ℕ) : grid t n (n+1) = t := by
  simp only [grid,Nat.cast_add,Nat.cast_one]
  field_simp

theorem grid_mesh (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) : Mesh (grid t n) (n+1) (accuracy n) := by
  have hn : (0:ℝ) < n+1 := by positivity
  have hu : t/((n:ℝ)+1) ≤ accuracy n := div_le_div_of_nonneg_right ht.2 hn.le
  refine ⟨by simp [grid],fun i k h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    (div_nonneg ht.1 hn.le),by rw [grid_end]; exact ht.2,(accuracy_pos n).le,?_⟩
  intro k hk
  constructor
  · refine (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k)).trans_lt ?_
    rw [accuracy,← mul_div_assoc,mul_one,div_lt_one hn]
    exact_mod_cast hk
  · rw [grid,grid,Nat.cast_succ,add_mul,one_mul,add_sub_cancel_left]
    exact hu

theorem integralError_nonneg (τ : ℕ → ℝ) (n : ℕ) : 0 ≤ integralError e j τ n :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- Convergence of the elementary integrand in time-space L² and
of its stochastic sum in L² of the underlying probability space. -/
def Approximates (t : ℝ) (Z : Sample e → ℝ) (τ : ℕ → ℕ → ℝ) (N : ℕ → ℕ) : Prop :=
  (∀ k, τ k 0 = 0) ∧ (∀ k, τ k (N k) = t) ∧
  Tendsto (fun k => integralError e j (τ k) (N k)) atTop (𝓝 0) ∧
  Tendsto (fun k => second (law e) (Z - integralSum e j (τ k) (N k))) atTop (𝓝 0)

theorem integral_limit {N : ℕ → ℕ} {u : ℕ → ℕ → ℝ} {d : ℕ → ℝ}
    (hm : ∀ k, Mesh (u k) (N k) (d k)) (ha : ∀ k, u k 0 = 0)
    (hb : ∀ k, u k (N k) = t) (hd : Tendsto d atTop (𝓝 0)) :
    Approximates e j t (X e j t-X e j 0) u N := by
  have hv := hd.mul_const (e.L^2)
  rw [zero_mul] at hv
  refine ⟨ha,hb,squeeze_zero (fun _ => integralError_nonneg e j _ _)
    (fun k => integrand_error e j (hm k)) hv,?_⟩
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) _ hv
  intro k
  simpa only [ha,hb,second] using sum_error e j (hm k)

theorem integral_uniform (ht : t ∈ Icc (0:ℝ) 1) :
    Approximates e j t (X e j t-X e j 0) (grid t) (fun n => n+1) :=
  integral_limit e j (grid_mesh ht) (by simp [grid]) (grid_end t) accuracy_zero

end RegularCapacity.GaussianPath
end
