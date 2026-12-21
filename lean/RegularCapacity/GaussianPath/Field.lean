import RegularCapacity.Step.Predict
import RegularCapacity.GaussianPath.RowCenter

/-!
# Predictable matrix fields and their elementary integrals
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
variable {K H : ℝ → Index e → Sample e → ℝ} {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}

structure Field (K : ℝ → Index e → Sample e → ℝ) : Prop where
  known : ∀ {s : ℝ}, 0 ≤ s → s < 1 → ∀ q, StronglyMeasurable[info e s] (K s q)
  four : ∀ {s : ℝ}, 0 ≤ s → s < 1 → ∀ q, MemLp (K s q) 4 (law e)
  joint : ∀ q, Measurable (fun z : ℝ × Sample e => K z.1 q z.2)
  bounded : ∀ q, ∃ C, ∀ {s : ℝ}, 0 ≤ s → s < 1 → second (law e) (K s q) ≤ C

def elementary (K : ℝ → Index e → Sample e → ℝ) (τ : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, pulse (K (τ k)) (dW e (τ k) (τ (k+1)))
def vol (K : ℝ → Index e → Sample e → ℝ) (u : ℝ) (w : Sample e) := ∑ q, (K u q w)^2
def compensator (K : ℝ → Index e → Sample e → ℝ) (s t : ℝ) (w : Sample e) :=
  ∫ u in Ioo s t, vol e K u w
def gapAt (K : ℝ → Index e → Sample e → ℝ) (s t : ℝ) :=
  mass (law e) (K t - K s)
def meshCost (K : ℝ → Index e → Sample e → ℝ) (τ : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, ∫ u in Ioo (τ k) (τ (k+1)), gapAt e K (τ k) u

namespace Field
variable {e : Experiment.{u}} {K H : ℝ → Index e → Sample e → ℝ} (h : Field e K)
include h

theorem two (hs : 0 ≤ s) (hu : s < 1) (q : Index e) : MemLp (K s q) 2 (law e) :=
  (h.four hs hu q).mono_exponent (by norm_num)

theorem predict (hs : 0 ≤ s) (ht : s ≤ t) (hu : s < 1) :
    Predict (law e) (info e s) (K s) (dW e s t) :=
  ⟨info_le e s,h.known hs hu,h.two hs hu,dW_l2 e hs ht,
    fun q => mul_four (h.four hs hu q) (dW_l4 e q hs ht),dW_zero e hs ht⟩

theorem pulse_known (hs : 0 ≤ s) (ht : s ≤ t) (hu : s < 1) :
    StronglyMeasurable[info e t] (pulse (K s) (dW e s t)) :=
  Finset.stronglyMeasurable_sum _ fun q _ =>
    ((h.known hs hu q).mono (info_mono e ht)).mul (dW_known e ht q).stronglyMeasurable

theorem finite_sum (hm : Mesh τ n δ) : MemLp (elementary e K τ n) 2 (law e) :=
  memLp_finsetSum' _ fun k hk => (h.predict (hm.nonnegative k) (hm.order k)
    (hm.intervals k (Finset.mem_range.mp hk)).1).mem

theorem restricted_sum (hm : Mesh τ n δ) {D : Set (Sample e)} (hD : MeasurableSet[info e (τ 0)] D) :
    second ((law e).restrict D) (elementary e K τ n) =
      ∑ k ∈ Finset.range n, (τ (k+1) - τ k)*mass ((law e).restrict D) (K (τ k)) := by
  have hi (k) (hk : k < n) := h.predict (hm.nonnegative k) (hm.order k) (hm.intervals k hk).1
  have hd (k) := info_mono e (hm.mono (Nat.zero_le k)) D hD
  unfold elementary
  rw [serial (fun k hk => (hi k hk).mem.mono_measure Measure.restrict_le_self)]
  · exact Finset.sum_congr rfl fun k hk =>
      (hi k (Finset.mem_range.mp hk)).restricted (hd k) (dW_pair e (hm.nonnegative k) (hm.order k))
  intro k hk i hi'
  have he := hi'.trans hk
  exact restricted_zero (info_le e (τ k)) (hd k)
    ((h.pulse_known (hm.nonnegative i) (hm.order i) (hm.intervals i he).1).mono
      (info_mono e (hm.mono (Nat.succ_le_of_lt hi'))))
    (hi i he).mem (hi k hk).mem (hi k hk).center

end Field

end RegularCapacity.GaussianPath
end

/-!
# Time integrability and Fubini for the compensator
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable {e : Experiment.{u}} {s t : ℝ}
open Step
variable {K H : ℝ → Index e → Sample e → ℝ} {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}
variable {ν : Measure (Sample e)} [IsFiniteMeasure ν]
variable (h : Field e K)
include h

theorem Field.cost_meas (q : Index e) : Measurable (fun u => second ν (K u q)) := by
  have hh := Bridge.meas_marginal ν ((h.joint q).pow_const (2 : ℕ))
  unfold Bridge.marginal at hh
  exact hh

theorem Field.cost_int (hν : ν ≤ law e) (hs : 0 ≤ s) (hr : t ≤ 1) (q : Index e) :
    IntegrableOn (fun u => second ν (K u q)) (Ioo s t) := by
  obtain ⟨c,hc⟩ := h.bounded q
  refine (integrableOn_const (C := c) measure_Ioo_lt_top.ne).mono'
    (h.cost_meas q).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have ha := hs.trans hu.1.le
  have hb := hu.2.trans_le hr
  simp only [Real.norm_eq_abs,abs_of_nonneg (second_nonneg _)]
  exact (second_mono (h.two ha hb q) hν).trans (hc ha hb)

theorem Field.mass_int (hν : ν ≤ law e) (hs : 0 ≤ s) (hr : t ≤ 1) :
    IntegrableOn (fun u => mass ν (K u)) (Ioo s t) :=
  integrable_finsetSum _ (fun q _ => h.cost_int hν hs hr q)

theorem Field.gap_int (hs : 0 ≤ s) (hu : s < 1) (hr : t ≤ 1) (q : Index e) :
    IntegrableOn (fun u => second (law e) (K u q - K s q)) (Ioo s t) := by
  have hm : Measurable (fun z : ℝ × Sample e => (s,z.2)) := measurable_const.prodMk measurable_snd
  have hh := Bridge.meas_marginal (law e)
    (((h.joint q).sub ((h.joint q).comp hm)).pow_const (2 : ℕ))
  unfold Bridge.marginal at hh
  have hh' : Measurable (fun u => second (law e) (K u q - K s q)) := by
    simpa only [second,Function.comp_def,Pi.sub_apply] using hh
  have hi := h.cost_int (le_refl _) hs hr q
  refine ((hi.add (integrableOn_const (C := second (law e) (K s q))
    measure_Ioo_lt_top.ne)).const_mul 2).mono' hh'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hx
  simp only [Real.norm_eq_abs,abs_of_nonneg (second_nonneg _)]
  exact second_sub (h.two (hs.trans hx.1.le) (hx.2.trans_le hr) q) (h.two hs hu q)

theorem Field.gapAt_int (hs : 0 ≤ s) (hu : s < 1) (hr : t ≤ 1) :
    IntegrableOn (gapAt e K s) (Ioo s t) :=
  integrable_finsetSum _ (fun q _ => h.gap_int hs hu hr q)

omit [IsFiniteMeasure ν] in
theorem Field.volume_integral (hν : ν ≤ law e) (hs : 0 ≤ s) (hu : s < 1) :
    Integrable (vol e K s) ν ∧ ∫ w, vol e K s w ∂ν = mass ν (K s) := by
  have hi (q) (_ : q ∈ Finset.univ) := ((h.two hs hu q).mono_measure hν).integrable_sq
  exact ⟨integrable_finsetSum _ hi,integral_finsetSum _ hi⟩

theorem Field.volume_prod (hν : ν ≤ law e) (hs : 0 ≤ s) (hr : t ≤ 1) :
    Integrable (Function.uncurry (vol e K)) ((volume.restrict (Ioo s t)).prod ν) := by
  have hm : Measurable (Function.uncurry (vol e K)) :=
    Finset.measurable_sum Finset.univ (fun q _ => (h.joint q).pow_const (2 : ℕ))
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (h.volume_integral hν (hs.trans hu.1.le) (hu.2.trans_le hr)).1
  refine (h.mass_int hν hs hr).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  refine (h.volume_integral hν (hs.trans hu.1.le) (hu.2.trans_le hr)).2.symm.trans ?_
  exact integral_congr_ae (.of_forall fun w =>
    (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm)

theorem Field.comp_int (hν : ν ≤ law e) (hs : 0 ≤ s) (hr : t ≤ 1) :
    Integrable (compensator e K s t) ν :=
  (h.volume_prod hν hs hr).integral_prod_right

theorem Field.fubini (hν : ν ≤ law e) (hs : 0 ≤ s) (hr : t ≤ 1) :
    (∫ w, compensator e K s t w ∂ν) = ∫ u in Ioo s t, mass ν (K u) := by
  unfold compensator
  rw [← integral_integral_swap (h.volume_prod hν hs hr)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact (h.volume_integral hν (hs.trans hu.1.le) (hu.2.trans_le hr)).2

end RegularCapacity.GaussianPath
end

/-!
# The bracket calculation on arbitrary events in the initial history
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable {e : Experiment.{u}} {s t : ℝ}
open Step
variable {K H : ℝ → Index e → Sample e → ℝ} {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}
variable {ν : Measure (Sample e)} [IsFiniteMeasure ν]
variable (h : Field e K)
include h

omit [IsFiniteMeasure ν] in
theorem Field.compare_mass {b : ℝ} (hb : 0 < b) (hν : ν ≤ law e)
    (hs : 0 ≤ s) (hu : s < 1) (ht : 0 ≤ t) (hr : t < 1) :
    |mass ν (K t) - mass ν (K s)| ≤ b * mass ν (K t) + (1+b⁻¹)*gapAt e K s t := by
  rw [gapAt,mass,mass,mass,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun q _ =>
    compare_sq hb hν (h.two ht hr q) (h.two hs hu q)

theorem Field.compare_integral {b : ℝ} (hb : 0 < b) (hν : ν ≤ law e)
    (hs : 0 ≤ s) (hu : s < 1) (ht : s ≤ t) (hr : t ≤ 1) :
    |(∫ u in Ioo s t, mass ν (K u)) - (t-s) * mass ν (K s)| ≤
      b * (∫ u in Ioo s t, mass ν (K u)) + (1+b⁻¹)*(∫ u in Ioo s t, gapAt e K s u) := by
  have hi := h.mass_int hν hs hr
  have hj := h.gapAt_int hs hu hr
  have hv : IntegrableOn (fun _ => mass ν (K s)) (Ioo s t) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have he : (t-s) * mass ν (K s) = ∫ _ in Ioo s t, mass ν (K s) := by
    rw [setIntegral_const,Real.volume_real_Ioo,max_eq_left (sub_nonneg.2 ht),smul_eq_mul]
  rw [he,← integral_sub hi hv,← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul b) (hj.const_mul (1+b⁻¹))]
  exact abs_integral_le_integral_abs.trans <| setIntegral_mono_on (hi.sub hv).abs
    ((hi.const_mul b).add (hj.const_mul (1+b⁻¹))) measurableSet_Ioo
    (fun u h₀ => h.compare_mass hb hν hs hu (hs.trans h₀.1.le) (h₀.2.trans_le hr))

theorem Field.compare_mesh {b : ℝ} (hb : 0 < b) (hν : ν ≤ law e) (hm : Mesh τ n δ) :
    |(∫ u in Ioo (τ 0) (τ n), mass ν (K u)) -
      ∑ k ∈ Finset.range n, (τ (k+1) - τ k)*mass ν (K (τ k))| ≤
      b * (∫ u in Ioo (τ 0) (τ n), mass ν (K u)) + (1+b⁻¹)*meshCost e K τ n := by
  have hi (k) (hk : k < n) := h.mass_int hν (hm.nonnegative k) (hm.end_le hk)
  rw [← adjacent hm.mono hi,meshCost,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro k hk
  have h₀ := Finset.mem_range.mp hk
  exact h.compare_integral hb hν (hm.nonnegative k) (hm.intervals k h₀).1 (hm.order k) (hm.end_le h₀)

theorem Field.estimate {b : ℝ} (hb : 0 < b) (hm : Mesh τ n δ)
    {D : Set (Sample e)} (hD : MeasurableSet[info e (τ 0)] D)
    {Z : Sample e → ℝ} (hz : MemLp Z 2 (law e)) :
    |second ((law e).restrict D) Z - (∫ w in D, compensator e K (τ 0) (τ n) w ∂law e)| ≤
      b * (second ((law e).restrict D) Z + ∫ w in D, compensator e K (τ 0) (τ n) w ∂law e) +
        (1+b⁻¹) * (second (law e) (Z-elementary e K τ n) + meshCost e K τ n) := by
  have hl : (law e).restrict D ≤ law e := Measure.restrict_le_self
  have hi := h.compare_mesh hb hl hm
  rw [← h.fubini hl hm.first hm.last,← h.restricted_sum hm hD,abs_sub_comm] at hi
  have hj := compare_sq hb hl hz (h.finite_sum hm)
  exact (abs_sub_le _ _ _).trans ((add_le_add hj hi).trans (le_of_eq (by ring)))

end RegularCapacity.GaussianPath
end

/-!
# Conditional isometry from elementary L² convergence
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u
variable {e : Experiment.{u}} {s t : ℝ}
open Step
variable {K H : ℝ → Index e → Sample e → ℝ} {τ : ℕ → ℝ} {n : ℕ} {δ : ℝ}
variable {Z : Sample e → ℝ}

structure Integral (e : Experiment.{u}) (K : ℝ → Index e → Sample e → ℝ)
    (s t : ℝ) (Z : Sample e → ℝ) : Prop where
  field : Field e K
  start : 0 ≤ s
  le : s ≤ t
  finish : t ≤ 1
  pre : s < 1
  two : MemLp Z 2 (law e)
  coeff : Tendsto (fun n => meshCost e K (subgrid s t n) (n+1)) atTop (𝓝 0)
  value : Tendsto (fun n => second (law e) (Z-elementary e K (subgrid s t n) (n+1))) atTop (𝓝 0)

namespace Integral
variable (h : Integral e K s t Z)
include h

theorem restricted {D : Set (Sample e)} (hD : MeasurableSet[info e s] D) :
    second ((law e).restrict D) Z = ∫ w in D, compensator e K s t w ∂law e := by
  let a := second ((law e).restrict D) Z
  let c := ∫ w in D, compensator e K s t w ∂law e
  have hi (b : ℝ) (hb : 0 < b) : |a - c| ≤ b * (a+c) := by
    have hl := ((h.value.add h.coeff).const_mul (1+b⁻¹)).const_add (b*(a+c))
    rw [add_zero,mul_zero,add_zero] at hl
    apply ge_of_tendsto hl
    refine .of_forall fun n => ?_
    have hm := subgrid_mesh h.start h.le h.finish h.pre n
    have ha : subgrid s t n 0 = s := by simp [subgrid,grid]
    have hv : subgrid s t n (n+1) = t := by simp [subgrid,grid_end]
    have hz := h.field.estimate hb hm (D := D) (by rwa [ha]) h.two
    rw [ha,hv] at hz
    exact hz
  have h₀ : |a-c| ≤ 0 := by
    have hu := (tendsto_id'.mpr (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).mul_const (a+c)
    rw [zero_mul] at hu
    exact ge_of_tendsto hu (by filter_upwards [self_mem_nhdsWithin] with b hb; exact hi b hb)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h₀)

theorem conditional :
    (law e)[fun w => Z w ^ 2 | info e s] =ᵐ[law e]
      (law e)[compensator e K s t | info e s] := by
  have hi := h.field.comp_int (le_refl _) h.start h.finish
  refine ae_eq_condExp_of_forall_setIntegral_eq (info_le e s) hi
    (fun _ _ _ => integrable_condExp.integrableOn) ?_ stronglyMeasurable_condExp.aestronglyMeasurable
  intro D hD _
  rw [setIntegral_condExp (info_le e s) h.two.integrable_sq hD]
  exact h.restricted hD

theorem isometry :
    second (law e) Z = ∫ u in Ioo s t, mass (law e) (K u) := by
  have hi := h.restricted (D := univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at hi
  exact hi.trans (h.field.fubini (le_refl _) h.start h.finish)
end Integral

end RegularCapacity.GaussianPath
end
