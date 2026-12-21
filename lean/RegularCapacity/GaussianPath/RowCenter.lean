import RegularCapacity.GaussianPath.Rows
import RegularCapacity.Step.Contract

/-!
# Conditional centering of the continuous row martingale increments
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
variable (i : Fin e.rows) {τ : ℕ → ℝ} {n : ℕ} {r : ℝ}

theorem row_pulse_zero (hs : 0 ≤ s) (ht : s ≤ t) (hu : s < 1) :
    Integrable (pulse (rowKernel e i s) (dW e s t)) (law e) ∧
    (law e)[pulse (rowKernel e i s) (dW e s t) | info e s] =ᵐ[law e] 0 := by
  have hi (q) (_ : q ∈ Finset.univ) :=
    (rowKernel_l2 e i q hu).integrable_mul (dW_l2 e hs ht q)
  refine ⟨integrable_finsetSum' _ hi,sums_zero hi ?_⟩
  intro q hq
  exact times_zero (rowKernel_known e i q hs hu) ((dW_l2 e hs ht q).integrable one_le_two)
    (hi q hq) (dW_zero e hs ht q)

theorem rowSum_zero (h : Mesh τ n r) : (law e)[rowSum e i τ n | info e (τ 0)] =ᵐ[law e] 0 := by
  have hi (k) (hk : k ∈ Finset.range n) := row_pulse_zero e i (h.nonnegative k) (h.order k)
    (h.intervals k (Finset.mem_range.mp hk)).1
  exact sums_zero (fun k hk => (hi k hk).1) (fun k hk =>
    earlier (info_mono e (h.mono (Nat.zero_le k))) (info_le e (τ k)) (hi k hk).2)

theorem row_zero (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    (law e)[rowMartingale e i s t | info e s] =ᵐ[law e] 0 := by
  rcases ht.eq_or_lt with he|he
  · subst t
    have hz : rowDrift e i s s = 0 := by
      ext w
      simp [rowDrift,integratedDrift]
    simp [rowMartingale,hz]
  have hm := subgrid_mesh hs ht hr (he.trans_le hr)
  have hh := row_formula_uniform e i hs ht hr (he.trans_le hr)
  refine Step.closed (info_le e s) (row_l2 e i s hr) (fun k => rowSum_l2 e i (hm k))
    (fun k => ?_) hh.2.2.2
  have ha := rowSum_zero e i (hm k)
  rwa [hh.1] at ha

end RegularCapacity.GaussianPath
end

/-!
# Adaptedness of the time integral and the row process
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
variable (i : Fin e.rows) {τ : ℕ → ℝ} {n : ℕ} {r : ℝ}

theorem elapsed_known (j : Fin e.cols) (p : Index e) (s t : ℝ) :
    StronglyMeasurable[info e t] (elapsed e j p s t) := by
  let := metric e
  let := countable_topology e
  let B (v : ℝ) := Y e (min v t)
  have hb : Measurable[(inferInstance : MeasurableSpace ℝ).prod (info e t)] (Function.uncurry B) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun w => ?_) (fun u => ?_)
    · exact (Motion.Y_cont Canonical.observations w).comp (continuous_id.min continuous_const)
    · have h := min_le_right u t
      exact (read_meas e _).comp
        ((Measurable.of_comap_le le_rfl : Measurable[info e (min u t)] (past e (min u t))).mono
          (info_mono e h) le_rfl)
  have hv := (entry_at e j p).comp (measurable_fst.prodMk
    ((continuous_const_smul √e.n).measurable.comp hb))
  have he : elapsed e j p s t = fun w => ∫ u in Ioo s t,
      HeatSpace.V e.n e.F √(1-u) (√e.n • B u w) j p := by
    ext w
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simp only [B,min_eq_left hu.2.le]
    rfl
  rw [he]
  let := info e t
  simpa only [Function.comp_def,Function.uncurry] using
    (hv.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioo s t)))

theorem rowDrift_known (s : ℝ) (hr : t ≤ 1) :
    StronglyMeasurable[info e t] (rowDrift e i s t) := by
  rw [row_drift e i s hr,contract]
  exact (Finset.stronglyMeasurable_sum _ (fun j _ => elapsed_known e j (i,j) s t)).const_smul _

theorem rowValue_known (s : ℝ) : StronglyMeasurable[info e s] (rowValue e i s) := by
  rw [row_value,contract]
  exact (Finset.stronglyMeasurable_sum _ fun j _ =>
    (raw_known e (i,j) s).mul (adapted e s j).stronglyMeasurable).const_smul _

theorem rowMartingale_known (ht : s ≤ t) (hr : t ≤ 1) :
    StronglyMeasurable[info e t] (rowMartingale e i s t) :=
  ((rowValue_known e i t).sub ((rowValue_known e i s).mono
    (info_mono e ht))).sub (rowDrift_known e i s hr)

end RegularCapacity.GaussianPath
end

/-!
# The row product after subtracting the integrated drift is a martingale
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
variable (i : Fin e.rows) {τ : ℕ → ℝ} {n : ℕ} {r : ℝ}

theorem elapsed_add (j : Fin e.cols) (p : Index e) {a : ℝ} (ha : a ≤ s)
    (ht : s ≤ t) (hr : t ≤ 1) :
    elapsed e j p a s + elapsed e j p s t = elapsed e j p a t := by
  ext w
  let f := fun u => U e j u p w
  have hi {u v : ℝ} (h₁ : u ≤ v) (h₂ : v ≤ 1) : IntervalIntegrable f volume u v :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h₁).mpr
      ((U_time e j p h₂ u w).integrable one_le_two)
  have hh := intervalIntegral.integral_add_adjacent_intervals (hi ha (ht.trans hr)) (hi ht hr)
  rw [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le (ha.trans ht),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc,← setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hh
  exact hh

theorem row_add {a : ℝ} (ha : a ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    rowMartingale e i a s + rowMartingale e i s t = rowMartingale e i a t := by
  have he : rowDrift e i a s + rowDrift e i s t = rowDrift e i a t := by
    rw [row_drift e i a (ht.trans hr),row_drift e i s hr,row_drift e i a hr,
      contract,contract,contract,← smul_add,← Finset.sum_add_distrib]
    simp only [elapsed_add e _ _ ha ht hr]
  unfold rowMartingale
  rw [← he]
  ring

theorem row_tower (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    (law e)[rowMartingale e i 0 t | info e s] =ᵐ[law e] rowMartingale e i 0 s := by
  rw [← row_add e i hs ht hr]
  have hi := (row_l2 e i 0 (ht.trans hr)).integrable one_le_two
  refine (condExp_add hi ((row_l2 e i s hr).integrable one_le_two) _).trans ?_
  rw [condExp_of_stronglyMeasurable (info_le e s) (rowMartingale_known e i hs (ht.trans hr)) hi]
  filter_upwards [row_zero e i hs ht hr] with w hw
  simp [hw]

theorem rows_martingale :
    Martingale (fun u : Time => rowMartingale e i 0 u.val) (filtration e) (law e) :=
  ⟨fun u => rowMartingale_known e i u.property.1 u.property.2,
    fun u v h => row_tower e i u.property.1 h v.property.2⟩

end RegularCapacity.GaussianPath
end
