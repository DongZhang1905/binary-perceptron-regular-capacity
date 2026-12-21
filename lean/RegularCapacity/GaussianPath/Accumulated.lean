import RegularCapacity.GaussianPath.Envelope
import RegularCapacity.Step.Characteristics

/-!
# Integrated covariance paths in the original matrix coordinates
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

def PathIntegrable (K : ℝ → Index e → Sample e → ℝ) : Prop :=
  ∀ w, IntegrableOn (fun v => vol e K v w) (Ioo 0 1)

theorem vol_nonneg (K : ℝ → Index e → Sample e → ℝ) (s : ℝ) (w : Sample e) :
    0 ≤ vol e K s w := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem path_integrable (h : Field e K) (hb : ∀ w, ∃ C, ∀ v ∈ Ioo (0:ℝ) 1, vol e K v w ≤ C) :
    PathIntegrable e K := by
  intro w
  have hm : Measurable (fun v => vol e K v w) :=
    Finset.measurable_sum Finset.univ fun q _ =>
      ((h.joint q).comp (measurable_id.prodMk measurable_const)).pow_const (2 : ℕ)
  obtain ⟨c,hc⟩ := hb w
  refine (integrableOn_const (C := c) (measure_Ioo_lt_top.ne)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  rw [Real.norm_of_nonneg (vol_nonneg e _ _ _)]
  exact hc v hv

theorem col_time (j : Fin e.cols) : PathIntegrable e (U e j) :=
  path_integrable e (output_field e j) fun w =>
    ⟨e.L^2,fun _ hv => column_energy e hv.2 w j⟩

theorem row_time (i : Fin e.rows) : PathIntegrable e (rowKernel e i) := by
  refine path_integrable e (row_field e i) fun w => ?_
  obtain ⟨c,hc,hv⟩ := design_bounded e w
  exact ⟨2*(e.L^2*c+1),fun v hu => row_energy e hu.2 w hc (hv v ⟨hu.1.le,hu.2.le⟩) i⟩

theorem comp_cont (h : PathIntegrable e K) (w : Sample e) :
    ContinuousOn (fun t => compensator e K 0 t w) (Icc 0 1) := primitive_cont (h w)

theorem comp_diff (h : PathIntegrable e K) (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    compensator e K 0 t - compensator e K 0 s = compensator e K s t := by
  ext w
  exact primitive_increment (h w) hs ht hr

theorem comp_cap (ht : s ≤ t) (w : Sample e) {C : ℝ} (hb : ∀ v ∈ Ioo s t, vol e K v w ≤ C) :
    0 ≤ compensator e K s t w ∧ compensator e K s t w ≤ C * (t-s) := by
  have hn : 0 ≤ compensator e K s t w := integral_nonneg fun _ => vol_nonneg e _ _ _
  refine ⟨hn,(Real.norm_of_nonneg hn).symm.le.trans (integral_cap ht ?_)⟩
  intro v hu
  rw [Real.norm_of_nonneg (vol_nonneg e _ _ _)]
  exact hb _ hu

theorem step_center {M : ℝ → Sample e → ℝ} (h : PathIntegrable e K)
    (hi : Integral e K s t (M t - M s)) :
    (law e)[squareStep M (compensator e K 0) s t | info e s] =ᵐ[law e] 0 := by
  change (law e)[(fun w => ((M t-M s) w)^2) - (compensator e K 0 t-compensator e K 0 s)
    | info e s] =ᵐ[law e] 0
  rw [comp_diff e h hi.start hi.le hi.finish]
  exact minus_zero hi.two.integrable_sq (hi.field.comp_int (le_refl _) hi.start hi.finish)
    hi.conditional EventuallyEq.rfl

end RegularCapacity.GaussianPath
end

/-!
# Drift regularity and variation of the compensated row paths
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
variable (i : Fin e.rows)

def velocity (v : ℝ) (w : Sample e) := (√e.n)⁻¹ * ∑ j, V e w v j (i,j)

theorem velocity_int (w : Sample e) : IntegrableOn (fun v => velocity e i v w) (Ioo 0 1) :=
  (integrable_finsetSum _ (fun j _ =>
    (U_time e j (i,j) (le_refl 1) 0 w).integrable one_le_two)).const_mul _

theorem velocity_bound (hu : s < 1) (w : Sample e) : ‖velocity e i s w‖ ≤ √e.n*e.L := by
  unfold velocity
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (√e.n)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  have hi (j) (_ : j ∈ Finset.univ) := slope_bound e hu w j (i,j)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hi) (by positivity)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,e.card_n,inv_mul_le_iff₀
    (Real.sqrt_pos.2 e.n_pos),← mul_assoc,← pow_two,Real.sq_sqrt e.n_pos.le]

theorem drift_bound (ht : s ≤ t) (hr : t ≤ 1) (w : Sample e) :
    ‖rowDrift e i s t w‖ ≤ √e.n*e.L*(t-s) :=
  integral_cap (f := fun v => velocity e i v w) ht fun _ hu =>
    velocity_bound e i (hu.2.trans_le hr) w

theorem drift_sq (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) (w : Sample e) :
    rowDrift e i s t w ^ 2 ≤ e.n * e.L^2 := by
  have hh := (drift_bound e i ht hr w).trans (mul_le_of_le_one_right
    (mul_nonneg (Real.sqrt_nonneg _) e.nonneg) ((sub_le_self _ hs).trans hr))
  have hv := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rwa [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt e.n_pos.le] at hv

theorem row_cont (w : Sample e) : Continuous (fun v => rowValue e i v w) :=
  continuous_finsetSum Finset.univ fun j _ => (entry_cont e w i j).mul (continuous e w j)

theorem drift_cont (w : Sample e) : ContinuousOn (fun v => rowDrift e i 0 v w) (Icc 0 1) :=
  primitive_cont (velocity_int e i w)

theorem rowM_cont (w : Sample e) :
    ContinuousOn (fun v => rowMartingale e i 0 v w) (Icc 0 1) :=
  ((row_cont e i w).continuousOn.sub continuousOn_const).sub (drift_cont e i w)

theorem rowM_diff (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    rowMartingale e i 0 t - rowMartingale e i 0 s = rowMartingale e i s t := by
  rw [← row_add e i hs ht hr,add_sub_cancel_left]

theorem rowM_sq (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) {c : ℝ} (hc : 0 ≤ c) (w : Sample e)
    (ha : ∀ v ∈ Icc (0:ℝ) 1, Bound (Y e v w) c) :
    rowMartingale e i s t w ^ 2 ≤ 8*c*e.n + 2*(e.n*e.L^2) := by
  have h₁ := row_value_sq e w hc (ha s ⟨hs,ht.trans hr⟩) i
  have h₂ := row_value_sq e w hc (ha t ⟨hs.trans ht,hr⟩) i
  have h₃ := drift_sq e i hs ht hr w
  simp only [rowMartingale,Pi.sub_apply]
  linarith only [h₁,h₂,h₃,sq_nonneg (rowValue e i t w+rowValue e i s w),
    sq_nonneg (rowValue e i t w-rowValue e i s w+rowDrift e i s t w)]

end RegularCapacity.GaussianPath
end

/-!
# The hypotheses of the pathwise quadratic variation argument for every coordinate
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

theorem col_characteristics (j : Fin e.cols) :
    Characteristics (law e) (info e) (X e j) (compensator e (U e j) 0)
      (fun _ => 4+e.L^2) := by
  refine ⟨info_le e,fun _ _ h => info_mono e h,?_,
    fun w => ⟨(continuous e w j).continuousOn,comp_cont e (col_time e j) w⟩,memLp_const _,?_,?_⟩
  · intro u _ _
    exact ⟨(adapted e u j).stronglyMeasurable,compensator_known e (output_past e j) 0 u⟩
  · refine .of_forall fun w s t hs ht hr => ?_
    have hh := comp_cap e (K := U e j) ht w (fun _ hv => column_energy e (hv.2.trans_le hr) w j)
    have hi := congrFun (comp_diff e (col_time e j) hs ht hr) w
    rw [Pi.sub_apply] at hi
    rw [hi]
    refine ⟨hh.1,add_le_add ?_ (hh.2.trans (mul_le_of_le_one_right (sq_nonneg _)
      ((sub_le_self _ hs).trans hr)))⟩
    have hx : ‖X e j t w-X e j s w‖ ≤ 2 :=
      (norm_sub_le _ _).trans ((add_le_add (bounded e t w j) (bounded e s w j)).trans (by norm_num))
    have hv := pow_le_pow_left₀ (norm_nonneg _) hx 2
    norm_num [Real.norm_eq_abs,sq_abs] at hv
    exact hv
  intro u v hs ht hr hu
  exact step_center e (M := X e j) (col_time e j) (output_integral e j hs ht hr hu)

theorem row_characteristics (i : Fin e.rows) :
    ∃ B, Characteristics (law e) (info e) (rowMartingale e i 0)
      (compensator e (rowKernel e i) 0) B := by
  obtain ⟨A,hA,hn,ha⟩ := design_envelope e
  let B := fun w => (8*e.n + 2*e.L^2)*A w + (2*(e.n*e.L^2)+2)
  have hB : MemLp B 2 (law e) :=
    (hA.const_mul _).add (memLp_const _)
  refine ⟨B,info_le e,fun _ _ h => info_mono e h,?_,
    fun w => ⟨rowM_cont e i w,comp_cont e (row_time e i) w⟩,hB,?_,?_⟩
  · intro u hs hr
    exact ⟨rowMartingale_known e i hs hr,compensator_known e (row_past e i) 0 u⟩
  · filter_upwards [ha] with w hw
    intro s t hs ht hr
    have hh := comp_cap e (K := rowKernel e i) ht w (fun v hv =>
      row_energy e (hv.2.trans_le hr) w (hn w) (hw v ⟨hs.trans hv.1.le,hv.2.le.trans hr⟩) i)
    have hi := congrFun (comp_diff e (row_time e i) hs ht hr) w
    have hj := congrFun (rowM_diff e i hs ht hr) w
    rw [Pi.sub_apply] at hi hj
    rw [hi,hj]
    have := hn w
    have hq := hh.2.trans (mul_le_of_le_one_right (by positivity) ((sub_le_self _ hs).trans hr))
    refine ⟨hh.1,?_⟩
    unfold B
    linarith only [hq,rowM_sq e i hs ht hr (hn w) w hw]
  intro s t hs ht hr hu
  refine step_center e (row_time e i) ?_
  rw [rowM_diff e i hs ht hr]
  exact row_integral e i hs ht hr hu

end RegularCapacity.GaussianPath
end

/-!
# Identification of realized quadratic variation on all vanishing deterministic meshes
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
variable {clock : ℕ → ℕ → ℝ} {count : ℕ → ℕ} {width : ℕ → ℝ}

theorem col_realized (j : Fin e.cols) (hm : ∀ k, Mesh (clock k) (count k) (width k))
    (hd : Tendsto width atTop (𝓝 0)) :
    Tendsto (fun k => second (law e) (fun w =>
      (∑ l ∈ Finset.range (count k), (X e j (clock k (l+1)) w-X e j (clock k l) w)^2) -
        ∫ v in Ioo (clock k 0) (clock k (count k)), energy (V e w v j))) atTop (𝓝 0) := by
  refine ((col_characteristics e j).realized hm hd).congr fun k => ?_
  congr 1
  ext w
  have hi := congrFun (comp_diff e (col_time e j) (hm k).first
    ((hm k).mono (Nat.zero_le _)) (hm k).last) w
  rw [Pi.sub_apply] at hi
  rw [hi]
  rfl

theorem row_realized (i : Fin e.rows) (hm : ∀ k, Mesh (clock k) (count k) (width k))
    (hd : Tendsto width atTop (𝓝 0)) :
    Tendsto (fun k => second (law e) (fun w =>
      (∑ l ∈ Finset.range (count k), rowMartingale e i (clock k l) (clock k (l+1)) w ^ 2) -
        ∫ v in Ioo (clock k 0) (clock k (count k)),
          energy ((Y e v w * V e w v + noiseMatrix (ι := Fin e.rows) e.n (output e v w)) i)))
      atTop (𝓝 0) := by
  obtain ⟨B,h⟩ := row_characteristics e i
  refine (h.realized hm hd).congr fun k => ?_
  congr 1
  ext w
  have hi := congrFun (comp_diff e (row_time e i) (hm k).first
    ((hm k).mono (Nat.zero_le _)) (hm k).last) w
  rw [Pi.sub_apply] at hi
  rw [hi]
  refine congrArg (· - compensator e (rowKernel e i) (clock k 0) (clock k (count k)) w)
    (Finset.sum_congr rfl fun l hl => ?_)
  have he := congrFun (rowM_diff e i ((hm k).nonnegative l) ((hm k).order l)
    ((hm k).end_le (Finset.mem_range.mp hl))) w
  rw [Pi.sub_apply] at he
  rw [he]

end RegularCapacity.GaussianPath
end
