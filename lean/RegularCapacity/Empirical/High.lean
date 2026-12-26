import RegularCapacity.Replacement.Scale
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# A filter for high probability with changing dimensions
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Empirical

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Obstruction Replacement
open Smoothing (normal)
open scoped Real
variable {D : Type*} {Ω : D → Type*} [∀ d, MeasurableSpace (Ω d)]
  {dlim : Filter D} {μ : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (μ d)]

def high (dlim : Filter D) (μ : ∀ d, Measure (Ω d)) [∀ d, IsProbabilityMeasure (μ d)] :
    Filter (Σ d, Ω d) where
  sets := {s | Tendsto (fun d => risk (μ d) (fun x => (⟨d,x⟩ : Σ d, Ω d) ∈ s)) dlim (𝓝 0)}
  univ_sets := by
    simp [risk,tendsto_const_nhds]
  sets_of_superset := by
    intro s t hs hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => risk_nonneg)
      (fun d => risk_mono fun _ hx => hi hx)
  inter_sets := by
    intro s t hs ht
    change Tendsto _ _ _ at hs ht
    have he := hs.add ht
    rw [zero_add] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => risk_nonneg)
      (fun d => risk_and le_rfl le_rfl)

theorem high_iff {p : (Σ d, Ω d) → Prop} :
    (∀ᶠ w in high dlim μ, p w) ↔
      Tendsto (fun d => risk (μ d) (fun x => p ⟨d,x⟩)) dlim (𝓝 0) := Iff.rfl

theorem high_dim : Tendsto Sigma.fst (high dlim μ) dlim := by
  intro S hS
  apply high_iff.mpr
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hS] with d hd
  change (0:ℝ) = risk (μ d) (fun _ => d ∈ S)
  simp [risk,hd]

theorem high_of_ae {p : (Σ d, Ω d) → Prop}
    (h : ∀ᶠ d in dlim, ∀ᵐ x ∂μ d, p ⟨d,x⟩) : ∀ᶠ w in high dlim μ, p w := by
  refine high_iff.mpr (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with d hd
  exact (show risk (μ d) (fun x => p ⟨d,x⟩) = 0 by
    rw [risk,measureReal_def,ae_iff.mp hd,ENNReal.toReal_zero]).symm

theorem high_real {X : (Σ d, Ω d) → ℝ} {b : ℝ}
    (h : ∀ ε > 0, Tendsto (fun d =>
      (μ d).real {x | ε ≤ dist (X ⟨d,x⟩) b}) dlim (𝓝 0)) :
    Tendsto X (high dlim μ) (𝓝 b) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  apply high_iff.mpr
  simpa only [risk,not_lt] using h ε he

end RegularCapacity.Empirical
end

/-!
# The scalar law of large numbers for arbitrary finite iid samples
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Empirical

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Obstruction Replacement
open Smoothing (normal)
open scoped Real
variable {D : Type*} {Ω : D → Type*} [∀ d, MeasurableSpace (Ω d)]
  {dlim : Filter D} {μ : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (μ d)]
variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
  {g : E → ℝ} {ε : ℝ}

abbrev stream (ν : Measure E) [IsProbabilityMeasure ν] :=
  Measure.infinitePi (fun _ : ℕ => ν)

def take (n : ℕ) (s : ℕ → E) (i : Fin n) := s i.val

theorem take_law (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) :
    MeasurePreserving (take n) (stream ν) (Measure.pi fun _ : Fin n => ν) := by
  have hi : iIndepFun (fun j : ℕ => fun s : ℕ → E => s j) (stream ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => id) (fun _ => measurable_id)
  have hl (i : Fin n) : MeasurePreserving (fun s : ℕ → E => s i.val) (stream ν) ν :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i.val
  refine ⟨Measurable.of_eval fun i => (hl i).measurable,?_⟩
  have he := (hi.precomp (g := Fin.val (n := n)) Fin.val_injective).map_fun_eq_pi_map
    (fun i => (hl i).measurable.aemeasurable)
  simp only [(hl _).map_eq] at he
  exact he

def avg (g : E → ℝ) {n : ℕ} (s : Fin n → E) : ℝ := (∑ i, g (s i))/n

theorem avg_meas (hg : Measurable g) (n : ℕ) : Measurable (avg g (n := n)) :=
  (Finset.measurable_fun_sum _ (fun i _ => hg.comp (measurable_pi_apply i))).div_const _

theorem stream_ae (hg : Measurable g) (hi : Integrable g ν) :
    ∀ᵐ s ∂stream ν, Tendsto (fun n => avg g (take n s)) atTop (𝓝 (∫ x, g x ∂ν)) := by
  let X (j : ℕ) (s : ℕ → E) := g (s j)
  have hl (i : ℕ) : MeasurePreserving (fun s : ℕ → E => s i) (stream ν) ν :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i
  have hX : iIndepFun X (stream ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => g) (fun _ => hg)
  have he (i : ℕ) : IdentDistrib (X i) (X 0) (stream ν) (stream ν) := by
    exact ((hl i).hasLaw.identDistrib (hl 0).hasLaw).comp hg
  have hr := strong_law_ae_real X ((hl 0).integrable_comp hg.aestronglyMeasurable |>.mpr hi)
    (fun _ _ hij => hX.indepFun hij) he
  rw [show (∫ s, X 0 s ∂stream ν) = _ from Polarization.pull (hl 0) hg.aestronglyMeasurable] at hr
  filter_upwards [hr] with s hs
  simpa only [avg,take,X,← Fin.sum_univ_eq_sum_range] using! hs

end RegularCapacity.Empirical
end

/-!
# Transfer of the law of large numbers to coupled finite-dimensional experiments
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Empirical

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Obstruction Replacement
open Smoothing (normal)
open scoped Real
variable {D : Type*} {Ω : D → Type*} [∀ d, MeasurableSpace (Ω d)]
  {dlim : Filter D} {μ : ∀ d, Measure (Ω d)} [∀ d, IsProbabilityMeasure (μ d)]
variable {E : Type*} [MeasurableSpace E] {ν : Measure E} [IsProbabilityMeasure ν]
  {g : E → ℝ} {ε : ℝ}

theorem finite_lln (hg : Measurable g) (hi : Integrable g ν) (he : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : Fin n => ν).real
      {s | ε ≤ dist (avg g s) (∫ x, g x ∂ν)}) atTop (𝓝 0) := by
  have hm (n : ℕ) : Measurable (fun s : ℕ → E => avg g (take n s)) :=
    (avg_meas hg n).comp (take_law ν n).measurable
  have hp := tendstoInMeasure_of_tendsto_ae (μ := stream ν)
    (g := fun _ => ∫ x, g x ∂ν) (fun n => (hm n).aestronglyMeasurable) (stream_ae hg hi)
  refine (tendstoInMeasure_iff_measureReal_dist.mp hp ε he).congr ?_
  intro n
  have hs : MeasurableSet {s : Fin n → E | ε ≤ dist (avg g s) (∫ x, g x ∂ν)} :=
    measurableSet_le measurable_const ((avg_meas hg n).dist measurable_const)
  exact congrArg ENNReal.toReal ((take_law ν n).measure_preimage hs.nullMeasurableSet)

theorem sample_mean {r : D → ℕ} (hr : Tendsto r dlim atTop)
    {X : (d : D) → Ω d → Fin (r d) → E}
    (hl : ∀ d, MeasurePreserving (X d) (μ d) (Measure.pi fun _ => ν))
    (hg : Measurable g) (hi : Integrable g ν) :
    Tendsto (fun w : Σ d, Ω d => avg g (X w.1 w.2)) (high dlim μ) (𝓝 (∫ x, g x ∂ν)) := by
  refine high_real fun ε he => ((finite_lln hg hi he).comp hr).congr ?_
  intro d
  have hs : MeasurableSet {s : Fin (r d) → E | ε ≤ dist (avg g s) (∫ x, g x ∂ν)} :=
    measurableSet_le measurable_const ((avg_meas hg _).dist measurable_const)
  exact congrArg ENNReal.toReal ((hl d).measure_preimage hs.nullMeasurableSet).symm

theorem full_sample {r : D → ℕ} {X : (d : D) → Ω d → Fin (r d) → E}
    (hl : ∀ d, MeasurePreserving (X d) (μ d) (Measure.pi fun _ => ν))
    {p : E → Prop} (hp : ∀ᵐ x ∂ν, p x) :
    ∀ᶠ w in high dlim μ, ∀ i, p (X w.1 w.2 i) := by
  refine high_of_ae (Eventually.of_forall fun d => ?_)
  change ∀ᵐ x ∂μ d, ∀ i : Fin (r d), p (X d x i)
  refine ae_all_iff.mpr fun i => ?_
  exact ((measurePreserving_eval _ i).comp (hl d)).quasiMeasurePreserving.ae hp

end RegularCapacity.Empirical
end

/-!
# Convergence in probability at a prescribed aspect ratio
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Empirical

open MeasureTheory Filter Topology Set
open ProbabilityTheory Spectral Sampling Obstruction Replacement
open Smoothing (normal)
open scoped Real
variable {k : ℕ} {a b δ : ℝ} {U V : Fin k → Input k → ℝ} {c : Vec k}
  {f g : Input k → ℝ}

def ratio (d : ℕ × ℕ) := (d.1:ℝ)/d.2

def regime (a : ℝ) : Filter (ℕ × ℕ) :=
  comap Prod.snd atTop ⊓ comap ratio (𝓝 a)

theorem n_top (a : ℝ) : Tendsto Prod.snd (regime a) atTop :=
  tendsto_inf_left tendsto_comap

theorem aspect (a : ℝ) : Tendsto ratio (regime a) (𝓝 a) :=
  tendsto_inf_right tendsto_comap

theorem m_top (ha : 0 < a) : Tendsto Prod.fst (regime a) atTop := by
  have hn : Tendsto (fun d : ℕ × ℕ => (d.2:ℝ)) (regime a) atTop :=
    tendsto_natCast_atTop_atTop.comp (n_top a)
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine (hn.atTop_mul_pos ha (aspect a)).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with d hd
  exact mul_div_cancel₀ _ hd.ne'

abbrev World (k : ℕ) := Σ d : ℕ × ℕ, Draw k d.1 d.2
abbrev atLoad (k : ℕ) (a : ℝ) := high (regime a) (fun d => drawLaw k d.1 d.2)
abbrev m (w : World k) := w.1.1
abbrev n (w : World k) := w.1.2
def size (w : World k) : ℝ := n w
def mass (w : World k) : ℝ := m w

theorem size_top (k : ℕ) (a : ℝ) : Tendsto size (atLoad k a) atTop :=
  tendsto_natCast_atTop_atTop.comp ((n_top a).comp high_dim)

theorem mass_top (k : ℕ) (ha : 0 < a) : Tendsto mass (atLoad k a) atTop :=
  tendsto_natCast_atTop_atTop.comp ((m_top ha).comp high_dim)

theorem aspect_lim (k : ℕ) (a : ℝ) :
    Tendsto (fun w => mass w / size w) (atLoad k a) (𝓝 a) := (aspect a).comp high_dim

theorem large_size (k : ℕ) (a : ℝ) : ∀ᶠ w in atLoad k a, 0 < size w :=
  (size_top k a).eventually (eventually_gt_atTop 0)

theorem col_mean (a : ℝ) (hf : Measurable f) (hi : Integrable f (iid k)) :
    Tendsto (fun w => (∑ j, f (colDeck w.2 j)) / size w) (atLoad k a)
      (𝓝 (∫ s, f s ∂iid k)) :=
  sample_mean (n_top a) (X := fun d => colDeck (k := k) (m := d.1) (n := d.2))
    (fun _ => colDeck_law _ _ _) hf hi

theorem row_mean (ha : 0 < a) (hf : Measurable f) (hi : Integrable f (iid k)) :
    Tendsto (fun w => (∑ j, f (rowDeck w.2 j)) / size w) (atLoad k a)
      (𝓝 (a * ∫ s, f s ∂iid k)) := by
  have he := sample_mean (m_top ha) (X := fun d => rowDeck (k := k) (m := d.1) (n := d.2))
    (fun _ => rowDeck_law _ _ _) hf hi
  refine ((aspect_lim k a).mul he).congr' ?_
  filter_upwards [(mass_top k ha).eventually (eventually_gt_atTop 0)] with w hw
  change mass w/size w * ((∑ j, f (rowDeck w.2 j)) / mass w) = _
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ hw.ne']

end RegularCapacity.Empirical
end
