import RegularCapacity.Slide.Riemann
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Control of total variation by a lower bound on a central interval
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Slide

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
variable {a r s t : ℝ} {u v : ℝ → ℝ} {n i : ℕ}
variable {C : Clock} {g : ℝ → ℝ}

def outside (a : ℝ) := ((core a)ᶜ).indicator (fun _ => (1:ℝ))

theorem out_int (a : ℝ) : Integrable (outside a) timeMeasure :=
  (integrable_const 1).indicator measurableSet_Ioc.compl

theorem out_mass (ha : a ∈ Icc (0:ℝ) (1/3)) :
    (∫ t, outside a t ∂timeMeasure) = 3*a := by
  have hma : MeasurableSet (core a) := measurableSet_Ioc
  have ht : core a ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc ha.1 (back ha).2
  have h : (∫ _ in core a, (1:ℝ) ∂timeMeasure) = 1-2*a-a := by
    rw [timeMeasure,Measure.restrict_restrict hma,inter_eq_self_of_subset_left ht,
      setIntegral_const,Measure.real,core,Real.volume_Ioc,ENNReal.toReal_ofReal
        (by linarith only [ha.2]),smul_eq_mul,mul_one]
  rw [outside,integral_indicator hma.compl]
  have hh := integral_add_compl (μ := timeMeasure) (s := core a) measurableSet_Ioc
    (integrable_const (1:ℝ))
  have hi : (∫ _ : ℝ, (1:ℝ) ∂timeMeasure) = 1 := by simp [timeMeasure,Measure.real]
  rw [hi,h] at hh
  linarith only [hh]

theorem deviation_le (ha : a ∈ Icc (0:ℝ) (1/3))
    (hi : Integrable g timeMeasure) (hg : ∀ t, 0 ≤ g t)
    (hm : (∫ t, g t ∂timeMeasure) ≤ a^2)
    (hl : ∀ t ∈ core a, 1 - 4*a ≤ C.d t + g t) :
    C.deviation ≤ 16*a := by
  let f t := 4*a + g t + outside a t
  have hf : Integrable f timeMeasure :=
    ((integrable_const _).add hi).add (out_int a)
  have hv : (∫ _ : ℝ, (1:ℝ) ∂timeMeasure) = 1 := by simp [timeMeasure,Measure.real]
  have hv' : (∫ _ : ℝ, 4*a ∂timeMeasure) = 4*a := by simp [timeMeasure,Measure.real]
  have he : (∫ t, f t ∂timeMeasure) ≤ 8*a := by
    unfold f
    erw [integral_add ((integrable_const (4*a)).add hi) (out_int a),
      integral_add (integrable_const _) hi,out_mass ha,hv']
    nlinarith only [hm,ha.1,(front ha).2]
  have hb (t : ℝ) : 1 ≤ C.d t + f t := by
    unfold f outside
    by_cases ht : t ∈ core a
    · rw [indicator_of_notMem (show t ∉ (core a)ᶜ from fun h => h ht)]
      linarith only [hl t ht]
    rw [indicator_of_mem (show t ∈ (core a)ᶜ from ht)]
    linarith only [hg t,C.nonneg t,ha.1]
  have hh : C.deviation ≤ ∫ t, (C.d t - 1) + 2 * f t ∂timeMeasure := by
    apply integral_mono C.dev_int ((C.integrable.sub (integrable_const _)).add (hf.const_mul _))
    intro t
    have hp : 0 ≤ f t := by
      unfold f outside
      exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) ha.1) (hg t))
        (indicator_nonneg (fun _ _ => zero_le_one) _)
    change |C.d t - 1| ≤ C.d t - 1 + 2 * f t
    exact abs_le.mpr ⟨by linarith only [hb t],by linarith only [hp]⟩
  erw [integral_add (C.integrable.sub (integrable_const (1:ℝ))) (hf.const_mul _),
    integral_sub C.integrable (integrable_const _),C.total,hv,integral_const_mul] at hh
  linarith only [he,hh]

end RegularCapacity.Slide
end

/-!
# Smoothing a possibly singular variance profile by finitely many clocks
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Slide

open MeasureTheory Filter Topology Set
open ScalarClock
open Warp (Clock)
open Noise (Space)
variable {a r s t : ℝ} {u v : ℝ → ℝ} {n i : ℕ}
variable {C : Clock} {g : ℝ → ℝ}

theorem approximate (C : Clock) (ha : 0 < a) :
    ∃ g : ℝ → ℝ, Continuous g ∧ UniformContinuous g ∧ Integrable g timeMeasure ∧
      (∫ t, |C.d t - g t| ∂timeMeasure) ≤ a^2 := by
  let f := (Ioc (0:ℝ) 1).indicator C.d
  have hf : Integrable f volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr C.integrable
  obtain ⟨g,hg,he,hc,hi⟩ :=
    hf.exists_hasCompactSupport_integral_sub_le (pow_pos ha 2)
  refine ⟨g,hc,hg.uniformContinuous_of_continuous hc,hi.integrableOn,?_⟩
  refine le_trans ?_ he
  refine le_trans ?_ (setIntegral_le_integral (s := Ioc (0:ℝ) 1) (hf.sub hi).norm
    (Eventually.of_forall fun _ => norm_nonneg _))
  apply le_of_eq
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [f,indicator_of_mem ht,Real.norm_eq_abs]

def residue (ha : a ∈ Icc (0:ℝ) (1/3)) (C : Clock) (g : ℝ → ℝ) (i : Fin n) (t : ℝ) :=
  let B := clock (valid ha i)
  B.d t * |C.d (B.time t) - g (B.time t)|

theorem near (ha : a ∈ Icc (0:ℝ) (1/3)) (C : Clock) (g : ℝ → ℝ)
    (ht : t ∈ core a) (i : Fin n) :
    g (t + point a i) ≤ (shifted ha C i).d t + residue ha C g i t := by
  obtain ⟨hu,hv⟩ := middle (valid ha i) (core_sub ha.1 (point_mem ha.1 i) ht)
  simp only [shifted,move,residue,hu,hv,one_mul]
  linarith only [neg_le_abs (C.d (t + point a i) - g (t + point a i))]

theorem smooth (ha : a ∈ Ioc (0:ℝ) (1/3)) (hC : Regular C a) :
    ∃ n : ℕ, ∃ hn : 0 < n,
      (mixture hn (shifted (Ioc_subset_Icc_self ha) C)).deviation ≤ 16*a := by
  have ha' : a ∈ Icc (0:ℝ) (1/3) := Ioc_subset_Icc_self ha
  obtain ⟨g,hg,hu,hi,he⟩ := approximate C ha.1
  obtain ⟨n,hn,hs⟩ := quadrature hg hu ha.1
  let f : Fin n → ℝ → ℝ := residue ha' C g
  have hv (i : Fin n) : Integrable (f i) timeMeasure ∧
      (∫ t, f i t ∂timeMeasure) ≤ a^2 := by
    have hh := (clock (valid ha' i)).substitute (C.integrable.sub hi).abs
    exact ⟨hh.1,hh.2.trans_le he⟩
  refine ⟨n,hn,deviation_le ha' (avg_int (f := f) fun i => (hv i).1)
    (fun t => avg_nonneg fun i =>
      mul_nonneg ((clock (valid ha' i)).nonneg t) (abs_nonneg _)) ?_ ?_⟩
  · rw [avg_integral (f := f) fun i => (hv i).1]
    exact (avg_mono (g := fun _ => a^2) fun i => (hv i).2).trans_eq (avg_const hn _)
  intro t ht
  have hb := (lower ha.1 hC ht hi he).trans (hs t)
  have hc : 1 - 4*a ≤ avg (fun i : Fin n => g (t + point a i)) := by
    apply le_of_mul_le_mul_left _ ha.1
    linarith only [hb]
  have hh := avg_mono fun i : Fin n => near ha' C g ht i
  rw [avg_add] at hh
  exact hc.trans hh

theorem positive_mixture (hn : 0 < n) {F : Fin n → Clock}
    (h : ∀ i, ∀ᵐ t ∂timeMeasure, 0 < (F i).d t) :
    ∀ᵐ t ∂timeMeasure, 0 < (mixture hn F).d t := by
  filter_upwards [h ⟨0,hn⟩] with t ht
  exact div_pos (Finset.sum_pos' (fun i _ => (F i).nonneg t)
    ⟨⟨0,hn⟩,Finset.mem_univ _,ht⟩) (by positivity)

theorem positive_move (B : Clock) (hB : ∀ᵐ t ∂timeMeasure, 0 < B.d t)
    (hC : ∀ᵐ t ∂timeMeasure, 0 < C.d t) :
    ∀ᵐ t ∂timeMeasure, 0 < (move B C).d t := by
  filter_upwards [B.pull hC,hB] with t ht hp
  exact mul_pos hp (ht hp)

end RegularCapacity.Slide
end
