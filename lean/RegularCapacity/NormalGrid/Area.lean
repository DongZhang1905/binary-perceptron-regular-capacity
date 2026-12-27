import RegularCapacity.NormalGrid.Table
import RegularCapacity.Smoothing.Normal
import RegularCapacity.Sampling.UniformDraw

/-!
# Integrating the relative estimates for the unnormalized bin weights
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.NormalGrid

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal)
open Real (exp)
open scoped Real
variable {m : ℕ}

def densityScale : ℝ := 1 / √(2 * Real.pi)
def cellScale (m : ℕ) := densityScale * gap m
def law (m : ℕ) (j : Bin m) := normal.real (region m j)
def middleSet (m : ℕ) := Ioc (-(rad m:ℝ)) (rad m:ℝ)

theorem measurable_region (m : ℕ) (j : Bin m) : MeasurableSet (region m j) :=
  measurableSet_Ioc

theorem volume_region (hm : 0 < m) (j : Bin m) : volume.real (region m j) = gap m := by
  rw [region,Real.volume_real_Ioc,jump,max_eq_left (gap_pos hm).le]

theorem density_scale (x : ℝ) : gaussianPDFReal 0 1 x = densityScale*profile x := by
  simp [gaussianPDFReal,densityScale,profile,neg_div]

theorem density_pos : 0 < densityScale := by unfold densityScale; positivity

theorem cell_pos (hm : 0 < m) : 0 < cellScale m := mul_pos density_pos (gap_pos hm)

theorem law_eq (m : ℕ) (j : Bin m) :
    law m j = ∫ x in region m j, gaussianPDFReal 0 1 x := by
  rw [law,measureReal_def,gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

theorem integrate_bin (hm : 0 < m) (j : Bin m) :
    (1-2*(buffer m:ℝ))*law m j ≤ cellScale m * power m j ∧
    cellScale m * power m j ≤ law m j := by
  have hi := (integrable_gaussianPDFReal 0 1).integrableOn (s := region m j)
  have hc : IntegrableOn (fun _ => densityScale*(power m j:ℝ)) (region m j) volume :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  have he : cellScale m * power m j =
      ∫ _ in region m j, densityScale*(power m j:ℝ) := by
    rw [setIntegral_const,volume_region hm,smul_eq_mul,cellScale]
    ring
  have hh : ∀ᵐ x ∂volume.restrict (region m j),
      (1-2*(buffer m:ℝ))*gaussianPDFReal 0 1 x ≤ densityScale*(power m j:ℝ) ∧
      densityScale*(power m j:ℝ) ≤ gaussianPDFReal 0 1 x := by
    filter_upwards [ae_restrict_mem (measurable_region m j)] with x hx
    obtain ⟨hl,hu⟩ := counts hm j hx
    rw [density_scale,mul_left_comm _ densityScale]
    exact ⟨mul_le_mul_of_nonneg_left hl density_pos.le,mul_le_mul_of_nonneg_left hu density_pos.le⟩
  rw [he,law_eq,← integral_const_mul]
  exact ⟨integral_mono_ae (hi.const_mul _) hc (hh.mono fun _ h => h.1),
    integral_mono_ae hc hi (hh.mono fun _ h => h.2)⟩

theorem sum_area (hm : 0 < m) :
    ∑ j : Bin m, law m j = normal.real (middleSet m) := by
  unfold middleSet
  rw [← cover hm,measureReal_iUnion_fintype (disjoint hm) (measurable_region m)]
  rfl

end RegularCapacity.NormalGrid
end

/-!
# Clipped probability mass and per-bin lower probabilities
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.NormalGrid

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal)
open Real (exp)
open scoped Real
variable {m : ℕ}

theorem square_int : Integrable (fun x => x^2) normal := Smoothing.square.integrable_sq

theorem outside {x : ℝ} (hx : x ∉ middleSet m) : (rad m:ℝ) ≤ |x| := by
  by_contra! h
  exact hx ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩

theorem meas_middle (m : ℕ) : MeasurableSet (middleSet m) := measurableSet_Ioc

theorem covered (hm : 0 < m) : 1-(buffer m:ℝ) ≤ normal.real (middleSet m) := by
  have hr : (0:ℝ) < rad m := by exact_mod_cast rad_pos hm
  have he : (∫ _ in (middleSet m)ᶜ, (rad m:ℝ)^2 ∂normal) ≤ ∫ x, x^2 ∂normal := by
    apply le_trans _ (setIntegral_le_integral (s := (middleSet m)ᶜ) square_int (ae_of_all _ fun _ => sq_nonneg _))
    apply setIntegral_mono_on (integrable_const _).integrableOn square_int.integrableOn
      (meas_middle m).compl
    exact fun x hx => (pow_le_pow_left₀ hr.le (outside hx) 2).trans_eq (sq_abs _)
  rw [setIntegral_const,smul_eq_mul,measureReal_compl (meas_middle m),probReal_univ,Smoothing.second] at he
  have hx := ((le_div_iff₀ (show 0 < (rad m:ℝ)^2 by positivity)).mpr he).trans (cutoff hm)
  linarith only [hx]

theorem scale_estimate (hm : 0 < m) :
    (1-2*(buffer m:ℝ))*(1-buffer m) ≤ cellScale m * total m ∧
    cellScale m * total m ≤ 1 := by
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ => (integrate_bin hm i).1
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => (integrate_bin hm i).2
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_area hm,← sum_eq] at hl
  rw [← Finset.mul_sum,sum_area hm,← sum_eq] at hu
  exact ⟨(mul_le_mul_of_nonneg_left (covered hm) (by linarith only [small hm])).trans hl,
    hu.trans ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)⟩

theorem share (hm : 0 < m) (j : Bin m) :
    (1-6*(buffer m:ℝ))*law m j ≤ prob m (some j) ∧ (prob m (some j):ℝ) ≤ law m j := by
  rw [prob]
  push_cast
  exact mass_ratio hm (total_pos hm) measureReal_nonneg (cell_pos hm)
    (scale_estimate hm).2 (scale_estimate hm).1 (integrate_bin hm j).1 (integrate_bin hm j).2

end RegularCapacity.NormalGrid
end

/-!
# Taking exactly the advertised rational mass from each normal interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.NormalGrid

open MeasureTheory Filter Topology Set
open ProbabilityTheory
open Smoothing (normal)
open Real (exp)
open scoped Real
variable {m : ℕ}

theorem area_between {a b : ℝ} (h : a ≤ b) :
    normal.real (Ioc a b) = cdf normal b - cdf normal a := by
  have he : Ioc a b = Iic b \ Iic a := by ext; simp [and_comm]
  rw [he,cdf_eq_real,cdf_eq_real,measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic]

theorem portion {a b q : ℝ} (hab : a ≤ b) (h : q ∈ Icc 0 (normal.real (Ioc a b))) :
    ∃ s ⊆ Ioc a b, MeasurableSet s ∧ normal.real s = q := by
  rw [area_between hab] at h
  have hu : cdf normal a + q ∈ Icc (cdf normal a) (cdf normal b) :=
    ⟨le_add_of_nonneg_right h.1,by linarith only [h.2]⟩
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc hab Sampling.normal_cdf_continuous.continuousOn hu
  refine ⟨Ioc a c,Ioc_subset_Ioc le_rfl hc.2,measurableSet_Ioc,?_⟩
  rw [area_between hc.1,he,add_sub_cancel_left]

theorem kept (hm : 0 < m) (i : Bin m) :
    ∃ s ⊆ region m i, MeasurableSet s ∧ normal.real s = prob m (some i) := by
  refine portion ((bd_mono hm).monotone (Nat.le_succ _)) ⟨?_,(share hm i).2⟩
  exact le_trans (mul_nonneg (by linarith only [small hm]) measureReal_nonneg) (share hm i).1

scoped instance symbolMeas (m : ℕ) : MeasurableSpace (Symbol m) := ⊤

scoped instance symbolSingleton (m : ℕ) : MeasurableSingletonClass (Symbol m) :=
  ⟨fun _ => trivial⟩

structure Allocation (m : ℕ) (D : ℝ → Symbol m) : Prop where
  meas : Measurable D
  mass : ∀ i, normal.real {x | D x = some i} = prob m (some i)
  place : ∀ i, {x | D x = some i} ⊆ region m i

theorem allocate (hm : 0 < m) : ∃ D, Allocation m D := by
  classical
  choose s hs hm' hp using kept hm
  let D (x : ℝ) := if h : ∃ i, x ∈ s i then some h.choose else none
  have he (i : Bin m) : {x | D x = some i} = s i := by
    ext x
    change D x = some i ↔ x ∈ s i
    unfold D
    split
    next h =>
      rw [Option.some.injEq]
      refine ⟨fun hi => hi ▸ h.choose_spec,fun hx => ?_⟩
      by_contra hne
      exact Set.disjoint_left.mp (disjoint hm hne) (hs _ h.choose_spec) (hs i hx)
    next h => exact iff_of_false (by simp) (fun hx => h ⟨i,hx⟩)
  refine ⟨D,?_,fun i => by rw [he,hp],fun i => by rw [he]; exact hs i⟩
  apply measurable_to_countable'
  rintro (_|i)
  · have hc : D ⁻¹' {none} = (⋃ i, s i)ᶜ := by
      ext x
      change D x = none ↔ _
      rw [mem_compl_iff,mem_iUnion]
      unfold D
      split
      next h => simp [h]
      next h => simp [h]
    rw [hc]
    exact (MeasurableSet.iUnion hm').compl
  change MeasurableSet {x | D x = some i}
  rw [he]
  exact hm' i

end RegularCapacity.NormalGrid
end
