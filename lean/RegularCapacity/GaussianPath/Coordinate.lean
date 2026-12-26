import RegularCapacity.GaussianPath.EnergySlope
import RegularCapacity.Endpoint.Integrals

/-!
# L² oscillation estimates for individual column and compensated row martingales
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
open Tensor (gaussian)
open Canonical (observations)
variable {u : ℝ} {W : Sample e → ℝ}

def columnSwing (j : Fin e.cols) (s t : ℝ) := absPeak (colStep e j s) s t
def noiseSwing (i : Fin e.rows) (s t : ℝ) := absPeak (rowMartingale e i s) s t

theorem col_cont_from (j : Fin e.cols) (s : ℝ) (w : Sample e) :
    Continuous (fun u => colStep e j s u w) := (continuous e w j).sub continuous_const

theorem row_cont_from (i : Fin e.rows) (hs : 0 ≤ s) (hr : t ≤ 1) (w : Sample e) :
    ContinuousOn (fun u => rowMartingale e i s u w) (Icc s t) := by
  refine (((rowM_cont e i w).mono (Icc_subset_Icc hs hr)).sub
    (continuousOn_const (c := rowMartingale e i 0 s w))).congr ?_
  exact fun _ hu => (congrFun (rowM_diff e i hs hu.1 (hu.2.trans hr)) w).symm

theorem col_swing (j : Fin e.cols) (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    MemLp (columnSwing e j s t) 2 (law e) ∧
    second (law e) (columnSwing e j s t) ≤ 4*(height e j t-height e j s) := by
  rw [← delta_sq e j hs ht hr]
  refine abs_maximal (F := colStep e j s) (m := info e) (fun _ _ h => info_mono e h)
    (info_le e) ht ?_ (fun v _ => (X_l2 e j v).sub (X_l2 e j s)) ?_
    (fun w => (col_cont_from e j s w).continuousOn)
  · intro v hv
    exact (adapted e v j).stronglyMeasurable.sub
      ((adapted e s j).stronglyMeasurable.mono (info_mono e hv.1))
  intro v hv
  rw [colStep,colStep,sub_sub_sub_cancel_right]
  rcases hv.2.eq_or_lt with rfl|hh
  · simp
  exact (column_tested e 1).center j (hs.trans hv.1) hv.2 hr (hh.trans_le hr)

theorem noise_swing (i : Fin e.rows) (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    MemLp (noiseSwing e i s t) 2 (law e) ∧
    second (law e) (noiseSwing e i s t) ≤ 4*second (law e) (rowMartingale e i s t) := by
  refine abs_maximal (F := rowMartingale e i s) (m := info e) (fun _ _ h => info_mono e h)
    (info_le e) ht (fun _ hv => rowMartingale_known e i hv.1 (hv.2.trans hr))
    (fun _ hv => row_l2 e i s (hv.2.trans hr)) ?_ (row_cont_from e i hs hr)
  intro v hv
  rw [← row_add e i hv.1 hv.2 hr,add_sub_cancel_left]
  exact row_zero e i (hs.trans hv.1) hv.2 hr

theorem col_move (j : Fin e.cols) (hu : u ∈ Icc s t) (w : Sample e) :
    |X e j u w-X e j s w| ≤ columnSwing e j s t w :=
  le_upperPeak (F := fun v w => |colStep e j s v w|)
    (col_cont_from e j s w).abs.continuousOn hu

theorem noise_move (i : Fin e.rows) (hs : 0 ≤ s) (hu : u ∈ Icc s t) (hr : t ≤ 1)
    (w : Sample e) :
    |rowMartingale e i s u w| ≤ noiseSwing e i s t w :=
  le_upperPeak (F := fun v w => |rowMartingale e i s v w|) (row_cont_from e i hs hr w).abs hu

end RegularCapacity.GaussianPath
end

/-!
# Column bracket trace and its expectation on a whole time interval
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
open Tensor (gaussian)
open Canonical (observations)
variable {u : ℝ} {W : Sample e → ℝ}

def colMass (s t : ℝ) (w : Sample e) := ∑ j, compensator e (U e j) s t w

theorem colMass_trace (hs : 0 ≤ s) (hr : t ≤ 1) (w : Sample e) :
    colMass e s t w = (integratedGram (volume.restrict (Ioo s t)) (V e w)).trace := by
  have h := (restricted e w (Measure.restrict_mono (Ito.relative hs hr) le_rfl)).1
  exact Finset.sum_congr rfl fun j _ => (Endpoint.col_energy h j).2

theorem mass_int (hs : 0 ≤ s) (hr : t ≤ 1) :
    Integrable (colMass e s t) (law e) :=
  integrable_finsetSum _ fun j _ => (output_field e j).comp_int le_rfl hs hr

theorem mass_pos (s t : ℝ) (w : Sample e) : 0 ≤ colMass e s t w :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => vol_nonneg e _ _ _

theorem col_mean (j : Fin e.cols) (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    (∫ w, compensator e (U e j) s t w ∂law e) = height e j t-height e j s := by
  rcases ht.eq_or_lt with rfl|h
  · simp [compensator]
  have hi := (output_integral e j hs ht hr (h.trans_le hr)).restricted MeasurableSet.univ
  rw [Measure.restrict_univ,delta_sq e j hs ht hr] at hi
  exact hi.symm

theorem mass_mean (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    (∫ w, colMass e s t w ∂law e) = e.n*(meanSize e t - meanSize e s) := by
  unfold colMass
  rw [integral_finsetSum _ (fun j _ => (output_field e j).comp_int le_rfl hs hr),
    meanSize_eq,meanSize_eq,← sub_div,mul_div_cancel₀ _ e.n_pos.ne',← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => col_mean e j hs ht hr

theorem mass_le (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    (∫ w, colMass e s t w ∂law e) ≤ e.n := by
  rw [mass_mean e hs ht hr]
  exact mul_le_of_le_one_right e.n_pos.le
    ((sub_le_self _ (mean_range e s).1).trans (mean_range e t).2)

theorem mass_delta (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (w : Sample e) :
    colMass e 0 t w - colMass e 0 s w = colMass e s t w := by
  rw [colMass,colMass,colMass,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => congrFun (comp_diff e (col_time e j) hs ht hr) w

end RegularCapacity.GaussianPath
end

/-!
# The empirical square equation compares the random bracket to the deterministic mean clock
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
open Tensor (gaussian)
open Canonical (observations)
variable {u : ℝ} {W : Sample e → ℝ}

def massError (s t : ℝ) (w : Sample e) :=
  colMass e s t w/e.n-(meanSize e t-meanSize e s)

theorem trace_defect (s t : ℝ) (w : Sample e) :
    colDefect e Columns.Test.square s t w =
      magnitude e t w-magnitude e s w-colMass e s t w/e.n := by
  change _ = energy (output e t w)/e.n - energy (output e s w)/e.n - colMass e s t w/e.n
  rw [← sub_div,← sub_div,div_eq_inv_mul]
  refine congrArg (e.n⁻¹ * ·) ?_
  simp only [discrepancy,Ito.defect,Ito.residual,Columns.Test.square,Pi.zero_apply,mul_zero,
    integral_zero,sub_zero,integral_const_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Finset.sum_sub_distrib,X,energy,colMass,compensator,colVol]

theorem mass_error_eq (s t : ℝ) :
    massError e s t = centeredSize e t - centeredSize e s - colDefect e Columns.Test.square s t := by
  ext w
  rw [Pi.sub_apply,Pi.sub_apply,trace_defect,massError,centeredSize,centeredSize]
  ring

theorem mass_dispersion (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    MemLp (massError e s t) 2 (law e) ∧ second (law e) (massError e s t) ≤ 40*e.L^2/e.n := by
  have hb (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : ‖Columns.Test.square.d x‖ ≤ 2 := by
    change ‖2*x‖ ≤ 2
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_of_le_one_right (by norm_num) (abs_le.mpr hx)
  obtain ⟨hi,hv⟩ := col_ito e Columns.Test.square hb hs ht hr
  have hc : second (law e) (colDefect e Columns.Test.square s t) ≤ 4*e.L^2/e.n := by
    have := e.n_pos
    refine hv.trans ((div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (column_tested e 2).nonneg ((sub_le_self _ hs).trans hr))
      (sq_nonneg _)).trans ?_)
    unfold columnRate
    apply le_of_eq
    field_simp
    ring
  have hd := (centered_l2 e t).sub (centered_l2 e s)
  rw [mass_error_eq]
  refine ⟨hd.sub hi,(second_sub hd hi).trans ?_⟩
  rw [show 40*e.L^2/e.n = 10*(4*e.L^2/e.n) by ring]
  linarith only [second_sub (centered_l2 e t) (centered_l2 e s),
    centered_size e hs (ht.trans hr),centered_size e (hs.trans ht) hr,hc]

end RegularCapacity.GaussianPath
end

/-!
# A linear bound on the sum of terminal row martingale variances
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
open Tensor (gaussian)
open Canonical (observations)
variable {u : ℝ} {W : Sample e → ℝ}

theorem row_value_two (i : Fin e.rows) (s : ℝ) :
    MemLp (rowValue e i s) 2 (law e) := by
  rw [row_value]
  exact contract_l2 fun j => prodValue_l2 e j (i,j) s

theorem row_drift_two (i : Fin e.rows) (s : ℝ) (hr : t ≤ 1) :
    MemLp (rowDrift e i s t) 2 (law e) := by
  rw [row_drift e i s hr]
  exact contract_l2 fun j => elapsed_l2 e j (i,j) s hr

theorem row_start_zero (i : Fin e.rows) : rowValue e i 0 =ᵐ[law e] 0 := by
  filter_upwards [starts_zero e] with w hw
  simp [rowValue,hw]

theorem row_terminal_energy (hR : 1 ≤ R) (hm : e.m ≤ R*e.n) :
    ∑ i, second (law e) (rowValue e i 1) ≤ (cut R * e.n) * tailSum := by
  have := e.n_pos
  have hc := cut_pos hR
  unfold second
  rw [← integral_finsetSum _ (fun i _ => (row_value_two e i 1).integrable_sq)]
  refine mean_level (by positivity) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  intro k
  refine risk_transfer (design_risk e zero_lt_one le_rfl hR hm k) ?_
  intro w hw
  have hx := bounded_vector (bounded e 1 w)
  rw [e.card_n,one_pow,mul_one] at hx
  exact (hw (output e 1 w)).trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans
    (le_of_eq (by ring)))

theorem row_drift_energy (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (w : Sample e) :
    (∑ i, rowDrift e i s t w ^ 2) ≤ colMass e s t w * (t-s) := by
  rcases ht.eq_or_lt with rfl|h
  · simp [rowDrift,integratedDrift]
  have hv := (restricted e w (Measure.restrict_mono (Ito.relative hs hr) le_rfl)).1
  have hb := integrated_drift_bound hv e.n_pos e.card_n
  rw [measureReal_restrict_apply_univ,Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr ht),← colMass_trace e hs hr w] at hb
  exact (div_le_iff₀ (sub_pos.mpr h)).mp hb

theorem drift_terminal :
    ∑ i, second (law e) (rowDrift e i 0 1) ≤ e.n := by
  have hi (i) (_ : i ∈ Finset.univ) := (row_drift_two e i 0 (le_refl 1)).integrable_sq
  unfold second
  rw [← integral_finsetSum _ hi]
  refine (integral_mono (integrable_finsetSum _ hi) (mass_int e le_rfl le_rfl)
    (fun w => ?_)).trans (mass_le e le_rfl zero_le_one le_rfl)
  simpa only [sub_zero,mul_one] using row_drift_energy e le_rfl zero_le_one le_rfl w

def terminalFactor (R : ℝ) := 2*(cut R*tailSum+1)

theorem noise_terminal (hR : 1 ≤ R) (hm : e.m ≤ R*e.n) :
    ∑ i, second (law e) (rowMartingale e i 0 1) ≤ terminalFactor R * e.n := by
  have h (i) (_ : i ∈ Finset.univ) :
      second (law e) (rowMartingale e i 0 1) ≤
        2*(second (law e) (rowValue e i 1) + second (law e) (rowDrift e i 0 1)) := by
    have he : second (law e) (rowMartingale e i 0 1) =
        second (law e) (rowValue e i 1-rowDrift e i 0 1) := by
      apply integral_congr_ae
      filter_upwards [row_start_zero e i] with w hw
      simp only [rowMartingale,Pi.sub_apply,hw,Pi.zero_apply,sub_zero]
    rw [he]
    exact second_sub (row_value_two e i 1) (row_drift_two e i 0 le_rfl)
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,terminalFactor]
  linarith only [row_terminal_energy e hR hm,drift_terminal e]

end RegularCapacity.GaussianPath
end

/-!
# Pathwise bounds for the drift on each subinterval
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
open Tensor (gaussian)
open Canonical (observations)
variable {u : ℝ} {W : Sample e → ℝ}

theorem velocity_two (i : Fin e.rows) (s : ℝ) (hr : t ≤ 1) (w : Sample e) :
    MemLp (fun v => velocity e i v w) 2 (volume.restrict (Ioo s t)) :=
  (memLp_finsetSum _ fun j _ => U_time e j (i,j) hr s w).const_mul _

def driftCharge (i : Fin e.rows) (s t : ℝ) (w : Sample e) :=
  ∫ v in Ioo s t, velocity e i v w ^ 2

theorem velocity_sq (i : Fin e.rows) (u : ℝ) (w : Sample e) :
    velocity e i u w ^ 2 ≤ ∑ j, (V e w u j (i,j))^2 := by
  have he := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin e.cols => (1:ℝ)) (fun j => V e w u j (i,j))
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    e.card_n] at he
  rw [velocity,mul_pow,inv_pow,Real.sq_sqrt e.n_pos.le,inv_mul_le_iff₀ e.n_pos]
  exact he

theorem total_velocity_sq (u : ℝ) (w : Sample e) :
    (∑ i, velocity e i u w ^ 2) ≤ ∑ j, vol e (U e j) u w := by
  refine (Finset.sum_le_sum fun i _ => velocity_sq e i u w).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [vol,Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ => Finset.single_le_sum
    (f := fun k => (U e j u (i,k) w)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem drift_charge_total (hs : 0 ≤ s) (hr : t ≤ 1) (w : Sample e) :
    ∑ i, driftCharge e i s t w ≤ colMass e s t w := by
  have hi (i) (_ : i ∈ Finset.univ) := (velocity_two e i s hr w).integrable_sq
  have hu (j) (_ : j ∈ Finset.univ) := (col_time e j w).mono_set (Ito.relative hs hr)
  unfold colMass driftCharge compensator
  rw [← integral_finsetSum _ hi,← integral_finsetSum _ hu]
  exact integral_mono (integrable_finsetSum _ hi) (integrable_finsetSum _ hu)
    (fun v => total_velocity_sq e v w)

theorem drift_charge (i : Fin e.rows) (hs : 0 ≤ s) (hu : u ∈ Icc s t) (hr : t ≤ 1)
    (w : Sample e) : rowDrift e i s u w ^ 2 ≤ driftCharge e i s t w := by
  have hv := velocity_two e i s (hu.2.trans hr) w
  let a := rowDrift e i s u w
  have hh : 2*a*a ≤ driftCharge e i s u w + (u-s)*a^2 := quadratic hu.1 hv a
  have hb := mul_le_of_le_one_left (sq_nonneg a) ((sub_le_self _ hs).trans (hu.2.trans hr))
  have hle : a^2 ≤ driftCharge e i s u w := by linarith
  exact hle.trans (setIntegral_mono_set (velocity_two e i s hr w).integrable_sq
    (.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hv => ⟨hv.1,hv.2.trans_le hu.2⟩))

theorem row_move_sq (i : Fin e.rows) (hs : 0 ≤ s) (hu : u ∈ Icc s t) (hr : t ≤ 1)
    (w : Sample e) :
    (rowValue e i u w-rowValue e i s w)^2 ≤
      2*(noiseSwing e i s t w ^ 2+driftCharge e i s t w) := by
  have hm := pow_le_pow_left₀ (abs_nonneg _) (noise_move e i hs hu hr w) 2
  rw [sq_abs,rowMartingale,Pi.sub_apply,Pi.sub_apply] at hm
  have hd := drift_charge e i hs hu hr w
  linarith only [hm,hd,sq_nonneg (rowValue e i u w-rowValue e i s w-2*rowDrift e i s u w)]

end RegularCapacity.GaussianPath
end
