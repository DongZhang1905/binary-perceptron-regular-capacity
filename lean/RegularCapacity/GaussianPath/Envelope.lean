import RegularCapacity.Step.Envelope
import RegularCapacity.GaussianPath.Tests

/-!
# A square integrable envelope for the full matrix path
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
variable {R B : ℝ}

theorem starts_zero : ∀ᵐ w ∂law e, Y e 0 w = 0 := by
  have hh (q : Index e) : ∀ᵐ w ∂law e, Motion.X Canonical.observations 0 (w q) = 0 := by
    have h := (measurePreserving_eval (fun _ : Index e => Canonical.law) q).quasiMeasurePreserving.ae
      (Motion.process Canonical.observations).eval_zero_ae_eq_zero
    simpa only [Motion.X,Real.toNNReal_zero] using! h
  filter_upwards [ae_all_iff.mpr hh] with w hw
  ext i j
  change (√e.n)⁻¹ * Motion.X Canonical.observations 0 (w (i,j)) = 0
  rw [hw,mul_zero]

theorem design_envelope :
    ∃ A : Sample e → ℝ, MemLp A 2 (law e) ∧ (∀ w, 0 ≤ A w) ∧
      ∀ᵐ w ∂law e, ∀ u ∈ Icc (0:ℝ) 1, Bound (Y e u w) (A w) := by
  let R := max 1 (e.m/e.n)
  let C := cut R
  have hR : 1 ≤ R := le_max_left _ _
  have hm : e.m ≤ R*e.n := (div_le_iff₀ e.n_pos).mp (le_max_right _ _)
  let D := fun k : ℕ => {w | ¬ ∀ u ∈ Icc (0:ℝ) 1, Bound (Y e u w-Y e 0 w) (C*(k+1))}
  have hc : 0 < C := cut_pos hR
  have hb (k : ℕ) : (law e).real (toMeasurable (law e) (D k)) ≤ 4*Real.exp (-(k:ℝ)) := by
    rw [Measure.real_def,measure_toMeasurable]
    have hi : BrownianInputs (law e) (Y e) := Motion.motion Canonical.observations e.n
    have h₀ := hi.maximal le_rfl zero_le_one le_rfl
      (by positivity : 0 ≤ C*(k+1)) (show (1:ℝ)-0 ≤ 1 by simp)
    simp only [normalized,Real.sqrt_one,inv_one,one_smul,one_mul] at h₀
    refine h₀.trans ?_
    have hv := design_risk e zero_lt_one le_rfl hR hm k
    unfold C
    linarith only [hv]
  obtain ⟨A,ha,hn,hA⟩ := Step.cover C hc _ (fun k => measurableSet_toMeasurable _ (D k)) hb
  refine ⟨A,ha,hn,?_⟩
  filter_upwards [hA,starts_zero e] with w hw hz
  obtain ⟨k,hk,hv⟩ := hw
  have hi : w ∉ D k := fun h => hk (subset_toMeasurable _ (D k) h)
  intro u hu
  have he := (not_not.mp hi u hu).mono hv
  rwa [hz,sub_zero] at he

end RegularCapacity.GaussianPath
end

/-!
# Pathwise operator and energy bounds, including exceptional samples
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
variable {R B : ℝ}

theorem entry_cont (w : Sample e) (i : Fin e.rows) (j : Fin e.cols) :
    Continuous (fun s => Y e s w i j) := by
  have h : Continuous (fun u => Y e u w) := Motion.Y_cont Canonical.observations w
  exact (continuous_apply j).comp ((continuous_apply i).comp h)

theorem design_bounded (w : Sample e) :
    ∃ C ≥ 0, ∀ v ∈ Icc (0:ℝ) 1, Bound (Y e v w) C := by
  let f (t : ℝ) := ∑ i, energy (Y e t w i)
  have hc : Continuous f :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (entry_cont e w i j).pow 2
  obtain ⟨c,h⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) hc.continuousOn
  refine ⟨c,(norm_nonneg _).trans (h 0 ⟨le_rfl,zero_le_one⟩),?_⟩
  intro v hv x
  have hh (i) (_ : i ∈ Finset.univ) :
      ((Y e v w *ᵥ x) i)^2 ≤ energy (Y e v w i) * energy x :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Y e v w i) x
  refine (Finset.sum_le_sum hh).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h v hv)) (energy_nonneg x)

theorem output_energy (s : ℝ) (w : Sample e) : energy (output e s w) ≤ e.n := by
  have h := bounded_vector (bounded e s w)
  simpa only [e.card_n,one_pow,mul_one] using h

theorem row_energy (hs : s < 1) (w : Sample e) {c : ℝ} (hc : 0 ≤ c)
    (h : Bound (Y e s w) c) (i : Fin e.rows) :
    vol e (rowKernel e i) s w ≤ 2*(e.L^2*c+1) := by
  have hh := Spectral.row_bound e.n_pos (output_energy e s w) h hc (slope_control e hs w)
    (Pi.single i 1)
  rw [mulVec_single_one,energy_single,mul_one] at hh
  exact hh

theorem column_energy (hs : s < 1) (w : Sample e) (j : Fin e.cols) :
    vol e (U e j) s w ≤ e.L^2 := by
  have h := slope_control e hs w (Pi.single j 1)
  rw [mulVec_single_one,energy_single,mul_one] at h
  exact h

theorem row_value_sq (w : Sample e) {c : ℝ} (hc : 0 ≤ c) (h : Bound (Y e s w) c)
    (i : Fin e.rows) : (rowValue e i s w)^2 ≤ c*e.n := by
  have hi := h (output e s w)
  exact (Finset.single_le_sum (f := fun j => (rowValue e j s w)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (hi.trans (mul_le_mul_of_nonneg_left (output_energy e s w) hc))

end RegularCapacity.GaussianPath
end

/-!
# Measurability of the integrated covariance with respect to the full past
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
variable {K : ℝ → Index e → Sample e → ℝ}

abbrev Until (t : ℝ) := (inferInstance : MeasurableSpace ℝ).prod (info e t)

theorem stopped_design (t : ℝ) :
    Measurable[Until e t] (fun z : ℝ × Sample e => Y e (min z.1 t) z.2) := by
  let := metric e
  let B (u : ℝ) := Y e (min u t)
  refine measurable_uncurry_of_continuous_of_measurable (u := B) (fun w => ?_) (fun u => ?_)
  · exact (Motion.Y_cont Canonical.observations w).comp (continuous_id.min continuous_const)
  · exact (read_meas e _).comp
      ((Measurable.of_comap_le le_rfl : Measurable[info e (min u t)] (past e (min u t))).mono
        (info_mono e (min_le_right _ _)) le_rfl)

theorem stopped_X (j : Fin e.cols) (t : ℝ) :
    Measurable[Until e t] (fun z : ℝ × Sample e => X e j (min z.1 t) z.2) := by
  let B (u : ℝ) := X e j (min u t)
  refine measurable_uncurry_of_continuous_of_measurable (u := B) (fun w => ?_) (fun u => ?_)
  · exact (continuous e w j).comp (continuous_id.min continuous_const)
  exact (adapted e _ _).mono (info_mono e (min_le_right _ _)) le_rfl

def PastField (K : ℝ → Index e → Sample e → ℝ) : Prop :=
  ∀ t q, Measurable[Until e t] (fun z : ℝ × Sample e => K (min z.1 t) q z.2)

theorem output_past (j : Fin e.cols) : PastField e (U e j) := by
  intro t q
  let := countable_topology e
  let := info e t
  have hz := (continuous_const_smul √e.n).measurable.comp (stopped_design e t)
  have hm : Measurable[Until e t] (fun z : ℝ × Sample e => min z.1 t) :=
    measurable_fst.inf measurable_const
  simpa only [U,V,base,Function.comp_def] using (entry_at e j q).comp (hm.prodMk hz)

theorem row_past (i : Fin e.rows) : PastField e (rowKernel e i) := by
  intro t q
  let := info e t
  have hi (j : Fin e.cols) :
      Measurable[Until e t] (fun z : ℝ × Sample e => prodKernel e j (i,j) (min z.1 t) q z.2) := by
    have hx := (coord_cont e (i,j)).measurable.comp (stopped_design e t)
    have ha := (output_past e j t q)
    by_cases he : (i,j) = q
    · simp only [prodKernel,ite_eq_left he,Pi.add_apply]
      exact (hx.mul ha).add (stopped_X e j t)
    simp only [prodKernel,ite_eq_right he,add_zero]
    exact hx.mul ha
  simp only [row_kernel,contract_apply]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ (fun j _ => hi j))

theorem compensator_known (h : PastField e K) (s t : ℝ) :
    StronglyMeasurable[info e t] (compensator e K s t) := by
  let := info e t
  have hm : Measurable[Until e t] (fun z : ℝ × Sample e => vol e K (min z.1 t) z.2) :=
    Finset.measurable_sum Finset.univ fun q _ => (h t q).pow_const (2 : ℕ)
  have he : compensator e K s t = fun w => ∫ u in Ioo s t, vol e K (min u t) w := by
    ext w
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simp only [min_eq_left hu.2.le]
  rw [he]
  exact hm.stronglyMeasurable.integral_prod_left'

end RegularCapacity.GaussianPath
end
