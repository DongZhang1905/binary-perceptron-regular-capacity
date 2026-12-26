import RegularCapacity.GaussianPath.Swing
import RegularCapacity.GaussianPath.Criteria

/-!
# Separate bounds for the coordinate averages and the uniform mesh events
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
variable {τ : ℕ → ℝ} {n : ℕ}
variable {a : ℝ} {E : ℕ → Experiment.{u}}

theorem risk_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {C r : ℝ} (hi : MemLp Z 2 μ) (hb : second μ Z ≤ C) (hr : 0 < r) :
    risk μ (fun w => |Z w| ≤ r) ≤ C/r^2 := by
  have hv := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _)
    hi.integrable_sq (r^2)
  refine (measureReal_mono (μ := μ) (s₂ := {w | r^2 ≤ Z w^2}) ?_).trans ?_
  · intro w hw
    change r^2 ≤ Z w^2
    rw [← sq_abs (Z w)]
    exact pow_le_pow_left₀ hr.le (lt_of_not_ge hw).le 2
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hv.trans hb

def swingsGood (k : ℕ) (w : Sample e) :=
  sweep e (times e k) (count k) w ≤ swingLimit k

def clocksGood (k : ℕ) (w : Sample e) :=
  ∀ j ∈ Finset.range (count k+1),
    |centeredSize e (times e k j) w| ≤ meshWidth k ∧
    |massError e 0 (times e k j) w| ≤ meshWidth k ∧
    |distPeak e (times e k j) (times e k (j+1)) w| ≤ meshWidth k

theorem swings_summable (R : ℝ) : Summable (fun k => sweepFactor R/swingLimit k) := by
  simpa only [swingLimit,div_eq_mul_inv,inv_pow] using
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (by norm_num : (2:ℝ)⁻¹ < 1)).mul_left (sweepFactor R)

theorem swings_risk (h : Regime Gaussian.design a E) (k : ℕ) :
    ∀ᶠ i in atTop, risk (law (E i)) (swingsGood (E i) k) ≤
      sweepFactor (max 1 (a+1))/swingLimit k := by
  filter_upwards [h.aspect.eventually (gt_mem_nhds
    ((lt_add_one a).trans_le (le_max_right 1 _)))] with i hi
  exact sweep_risk _ (le_max_left _ _) ((div_le_iff₀ (E i).n_pos).mp hi.le)
    (times_partition _ k) (limit_pos k)

theorem clocks_risk (k : ℕ) :
    risk (law e) (clocksGood e k) ≤
      ((count k+1 : ℕ) : ℝ)*(204*(e.L^2/e.n)/(meshWidth k)^2) := by
  let P := fun j w =>
    |centeredSize e (times e k j) w| ≤ meshWidth k ∧
    |massError e 0 (times e k j) w| ≤ meshWidth k ∧
    |distPeak e (times e k j) (times e k (j+1)) w| ≤ meshWidth k
  have hd (j) (_ : j ∈ Finset.range (count k+1)) :
      risk (law e) (P j) ≤ 204*(e.L^2/e.n)/(meshWidth k)^2 := by
    have hu : times e k j ∈ Icc 0 1 := phys_mem e _
    have hv : times e k (j+1) ∈ Icc 0 1 := phys_mem e _
    obtain ⟨hi,hc⟩ := mass_dispersion e le_rfl hu.1 hu.2
    obtain ⟨hp,hb⟩ := peak_displacement e hu.1 ((times_partition e k).mono (Nat.le_succ j)) hv.2
    refine (risk_and (risk_sq (centered_l2 e _) (centered_size e hu.1 hu.2) (width_pos k))
      (risk_and (risk_sq hi hc (width_pos k)) (risk_sq hp hb (width_pos k)))).trans ?_
    exact le_of_eq (by ring)
  simpa only [Finset.card_range] using! risk_finset _ hd

theorem clocks_zero (h : Regime Gaussian.design a E) (k : ℕ) :
    Tendsto (fun i => risk (law (E i)) (clocksGood (E i) k)) atTop (𝓝 0) := by
  have hh := (((sublinear h).const_mul 204).div_const (meshWidth k ^ 2)).const_mul
    ((count k + 1 : ℕ) : ℝ)
  simp only [mul_zero,zero_div] at hh
  exact squeeze_zero (fun _ => risk_nonneg) (fun i => clocks_risk (E i) k) hh

end RegularCapacity.GaussianPath
end

/-!
# Uniform control of the energy and random trace between deterministic nodes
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
variable {τ : ℕ → ℝ} {n : ℕ}
variable {a : ℝ} {E : ℕ → Experiment.{u}}

theorem Partition.cover (h : Partition τ n) (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ j < n, s ∈ Icc (τ j) (τ (j+1)) := by
  have hn : 0 < n := by
    by_contra! he
    have hz := h.last
    rw [Nat.eq_zero_of_le_zero he,h.start] at hz
    exact zero_ne_one hz
  let S := (Finset.range n).filter fun k => τ k ≤ s
  have hS : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn,h.start.le.trans hs.1⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S id hS
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
  have hu := Finset.mem_range.mp hj
  refine ⟨j,hu,hj',?_⟩
  rcases (Nat.succ_le_of_lt hu).eq_or_lt with he|he
  · change j+1 = n at he
    rw [he,h.last]
    exact hs.2
  by_contra! hh
  exact (Nat.lt_succ_self j).not_ge (hmax _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr he,hh.le⟩))

theorem mag_diff (s t : ℝ) (w : Sample e) :
    |magnitude e t w-magnitude e s w| ≤ 2*√(distanceSq e s t w) := by
  let x := output e t w
  let y := output e s w
  have hsq (u : ℝ) : length (output e u w) ≤ √e.n := by
    have hi := bounded_vector (bounded e u w)
    rw [e.card_n,one_pow,mul_one] at hi
    exact Real.sqrt_le_sqrt hi
  have hh : |length x-length y| ≤ gap x y := by
    have h₁ := near_length x y
    have h₂ := near_length y x
    rw [gap_comm y x] at h₂
    rw [abs_le]
    constructor <;> linarith
  have hx : |length x+length y| ≤ 2*√e.n := by
    rw [abs_of_nonneg (add_nonneg (length_nonneg _) (length_nonneg _)),two_mul]
    exact add_le_add (hsq t) (hsq s)
  change |energy x/e.n - energy y/e.n| ≤ 2*√(energy (x-y)/e.n)
  rw [← sub_div,abs_div,abs_of_pos e.n_pos,← length_sq x,← length_sq y,
    sq_sub_sq,abs_mul,Real.sqrt_div (energy_nonneg _)]
  refine (div_le_div_of_nonneg_right (mul_le_mul hx hh (abs_nonneg _) (by positivity))
    e.n_pos.le).trans ?_
  have hn := (Real.sqrt_pos.mpr e.n_pos).ne'
  change _ ≤ 2*(gap x y /√e.n)
  apply le_of_eq
  have he := Real.sq_sqrt e.n_pos.le
  have := e.n_pos
  field_simp
  ring_nf
  simp [he,mul_comm]

def clockSlack (k : ℕ) := 2*√(2*meshWidth k) + 2*meshWidth k

theorem slack_zero : Tendsto clockSlack atTop (𝓝 0) := by
  simpa only [zero_add,add_zero,mul_zero,Real.sqrt_zero] using!
    (((width_zero.const_mul 2).sqrt.const_mul 2).add (width_zero.const_mul 2))

variable {k j : ℕ} {w : Sample e}

theorem block_move (h : clocksGood e k w) (hj : j < count k)
    (hu : u ∈ Icc (times e k j) (times e k (j+1))) :
    distanceSq e (times e k j) u w ≤ 2*meshWidth k := by
  have hi := (h j (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj))).2.2
  rw [two_mul]
  exact (displacement_le e hu w).trans (add_le_add (times_delta e k j).2
    ((le_abs_self _).trans hi))

end RegularCapacity.GaussianPath
end

/-!
# Uniformity over all physical times, including random times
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
variable {τ : ℕ → ℝ} {n : ℕ}
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {k : ℕ} {w : Sample e}

theorem mass_mono (w : Sample e) : MonotoneOn (fun t => colMass e 0 t w/e.n) (Icc 0 1) := by
  intro s hs t ht h
  refine div_le_div_of_nonneg_right (sub_nonneg.mp ?_) e.n_pos.le
  rw [mass_delta e hs.1 h ht.2]
  exact mass_pos _ _ _ _

theorem mass_uniform (h : clocksGood e k w) (hu : u ∈ Icc (0:ℝ) 1) :
    |massError e 0 u w| ≤ 2*meshWidth k := by
  obtain ⟨j,hj,hv⟩ := (times_partition e k).cover hu
  have h₀ : times e k j ∈ Icc 0 1 := phys_mem e _
  have h₁ : times e k (j+1) ∈ Icc 0 1 := phys_mem e _
  have ha := abs_le.mp (h j (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj))).2.1
  have hb := abs_le.mp (h (j+1) (Finset.mem_range.mpr (Nat.succ_lt_succ hj))).2.1
  have hc := (times_delta e k j).2
  have hd := mass_mono e w h₀ hu hv.1
  have he := mass_mono e w hu h₁ hv.2
  have hf := mean_mono e h₀ hu hv.1
  have hg := mean_mono e hu h₁ hv.2
  rw [abs_le]
  unfold massError at *
  constructor <;> linarith

theorem size_uniform (h : clocksGood e k w) (hu : u ∈ Icc (0:ℝ) 1) :
    |centeredSize e u w| ≤ clockSlack k := by
  obtain ⟨j,hj,hv⟩ := (times_partition e k).cover hu
  have h₀ : times e k j ∈ Icc 0 1 := phys_mem e _
  have h₁ : times e k (j+1) ∈ Icc 0 1 := phys_mem e _
  have ha := abs_le.mp (h j (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj))).1
  have hb := abs_le.mp ((mag_diff e (times e k j) u w).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (block_move e h hj hv)) (by norm_num)))
  have hc := (times_delta e k j).2
  have hf := mean_mono e h₀ hu hv.1
  have hg := mean_mono e hu h₁ hv.2
  rw [abs_le,clockSlack]
  unfold centeredSize at *
  constructor <;> linarith

theorem interval_uniform (h : clocksGood e k w) (hs : 0 ≤ s) (ht : s ≤ t) (hr : t ≤ 1) :
    |massError e s t w| ≤ 4*meshWidth k := by
  have h₁ := abs_le.mp (mass_uniform e h ⟨hs,ht.trans hr⟩)
  have h₂ := abs_le.mp (mass_uniform e h ⟨hs.trans ht,hr⟩)
  rw [abs_le,massError,← mass_delta e hs ht hr,sub_div]
  unfold massError at h₁ h₂
  constructor <;> linarith

theorem integrated_oscillation (h : swingsGood e k w) :
    meshWidth k * (∑ j ∈ Finset.range (count k),
      combined e (times e k j) (times e k (j+1)) w) ≤ 2*(meshWidth k*swingLimit k) := by
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((combined_le e (times_partition e k) w).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))) (width_pos k).le

end RegularCapacity.GaussianPath
end

/-!
# Uniform bound and a simultaneous modulus for the normalized matrix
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
variable {τ : ℕ → ℝ} {n : ℕ}
variable {a : ℝ} {E : ℕ → Experiment.{u}}

def matrixGood (K : ℝ) (k : ℕ) (w : Sample e) : Prop :=
  Y e 0 w = 0 ∧ (∀ t ∈ Icc (0:ℝ) 1, Bound (Y e t w) K) ∧
    ∀ j ∈ Finset.range (count k), ∀ v ∈ Icc (times e k j) (times e k (j+1)),
      Bound (Y e v w - Y e (times e k j) w) (meshWidth k*K)

def endRisk (K : ℝ) := risk (law e) (fun w => Bound (Y e 1 w) K)

theorem matrix_risk {K : ℝ} (hK : 0 ≤ K) (k : ℕ) :
    risk (law e) (matrixGood e K k) ≤ (2+2*count k)*endRisk e K := by
  have hb : BrownianInputs (law e) (Y e) := Motion.motion Canonical.observations e.n
  have hz : risk (law e) (fun w => Y e 0 w = 0) ≤ 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (ae_iff.mp (starts_zero e)) |>.le
  have hi : risk (law e) (fun w => Bound (normalized (Y e) 1 w) K) = endRisk e K := by
    simp [endRisk,normalized]
  have hp := hb.maximal (le_refl 0) zero_le_one (le_refl 1) hK
    (by norm_num : (1:ℝ)-0 ≤ 1)
  rw [hi,one_mul] at hp
  have hv (j) (_ : j ∈ Finset.range (count k)) :
      risk (law e) (fun w => ∀ v ∈ Icc (times e k j) (times e k (j+1)),
        Bound (Y e v w-Y e (times e k j) w) (meshWidth k*K)) ≤ 2*endRisk e K := by
    rw [← hi]
    exact hb.maximal (phys_mem e _).1 ((times_partition e k).mono (Nat.le_succ j))
      (phys_mem e _).2 hK (times_delta e k j).1
  have hd := risk_finset _ hv
  rw [Finset.card_range] at hd
  refine (risk_transfer (Q := matrixGood e K k) (risk_and hz (risk_and hp hd)) ?_).trans
    (le_of_eq (by ring))
  rintro w ⟨h₀,h₁,h₂⟩
  exact ⟨h₀,fun v hm => by simpa only [h₀,sub_zero] using h₁ v hm,h₂⟩

theorem matrix_zero (h : Regime Gaussian.design a E) :
    ∃ K ≥ 0, ∀ k, Tendsto (fun i => risk (law (E i)) (matrixGood (E i) K k)) atTop (𝓝 0) := by
  obtain ⟨K,hK,G,hG,he⟩ := cap_events h
  have hh : Tendsto (fun i => endRisk (E i) K) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => risk_nonneg) ?_ hG.2
    filter_upwards [he] with i hi
    exact measureReal_mono fun w hw hg => hw (hi w hg)
  refine ⟨K,hK,fun k => ?_⟩
  have hv := hh.const_mul (2+2*(count k:ℝ))
  rw [mul_zero] at hv
  exact squeeze_zero (fun _ => risk_nonneg) (fun i => matrix_risk (E i) hK k) hv

end RegularCapacity.GaussianPath
end

/-!
# Simultaneously selecting countably many empirical equations
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u f
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable {R B : ℝ}
open Tensor (gaussian)
open Canonical (observations)
variable {u : ℝ} {W : Sample e → ℝ}
variable {τ : ℕ → ℝ} {n : ℕ}
variable {a : ℝ} {E : ℕ → Experiment.{u}}
open Columns Remaining Projection
variable {S : Type f} [MeasurableSpace S] {μ₀ : Measure S}
variable {F : Information S} {Z : Lp ℝ 2 μ₀}

structure Probe where
  col : Columns.Test
  row : Columns.Test
  u : ℝ
  first : ∃ B, ∀ x, ‖row.d x‖ ≤ B
  second : ∃ D, ∀ x, ‖row.dd x‖ ≤ D

def errCol (q : Probe) := colDefect e q.col 0 (physical e q.u)
def errRow (q : Probe) := rowDefect e q.row 0 (physical e q.u)

theorem small_sq {g : ∀ i, Sample (E i) → ℝ}
    (h : ∀ i, MemLp (g i) 2 (law (E i)))
    (hs : Tendsto (fun i => Step.second (law (E i)) (g i)) atTop (𝓝 0)) :
    Small (fun i => law (E i)) g := by
  intro ε hε
  have hh := hs.div_const (ε^2)
  rw [zero_div] at hh
  exact squeeze_zero (fun _ => risk_nonneg) (fun i => risk_sq (h i) le_rfl hε) hh

theorem col_small (h : Regime Gaussian.design a E) (q : Probe) :
    Small (fun i => law (E i)) (fun i => errCol (E i) q) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Ito.slope_cont q.col).continuousOn (s := Icc (-1:ℝ) 1))
  have ht (i) := phys_mem (E i) q.u
  exact small_sq (fun i => (col_ito (E i) q.col hB le_rfl (ht i).1 (ht i).2).1)
    (columns_weak q.col h (fun _ => le_rfl) (fun i => (ht i).1) (fun i => (ht i).2))

theorem row_small (ha : 0 < a) (h : Regime Gaussian.design a E) (q : Probe) :
    Small (fun i => law (E i)) (fun i => errRow (E i) q) := by
  obtain ⟨B,hb⟩ := q.first
  obtain ⟨D,hd⟩ := q.second
  have ht (i) := phys_mem (E i) q.u
  refine small_sq (fun i => ?_) (rows_weak q.row ha h hb hd
    (fun _ => le_rfl) (fun i => (ht i).1) (fun i => (ht i).2))
  exact (row_ito (E i) q.row hb hd (le_max_left 1 (E i).aspect)
    ((div_le_iff₀ (E i).n_pos).mp (le_max_right _ _)) le_rfl (ht i).1 (ht i).2).1

structure Selected (a : ℝ) (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i))
    (K : ℝ) (q : ℕ → Probe) : Prop where
  positive : 0 < a
  regime : Regime Gaussian.design a E
  bound : 0 ≤ K
  sweep : ∀ᶠ k in atTop, ∀ᶠ i in atTop, swingsGood (E i) k (ω i)
  clocks : ∀ k, ∀ᶠ i in atTop, clocksGood (E i) k (ω i)
  design : ∀ k, ∀ᶠ i in atTop, matrixGood (E i) K k (ω i)
  column : ∀ k, Tendsto (fun i => errCol (E i) (q k) (ω i)) atTop (𝓝 0)
  row : ∀ k, Tendsto (fun i => errRow (E i) (q k) (ω i)) atTop (𝓝 0)
  small : Tendsto (fun i => bracket (V (E i) (ω i))/(E i).n) atTop (𝓝 0)
  ends : Tendsto (fun i => square (E i) (ω i)) atTop (𝓝 1)
  deficit : Tendsto (fun i => GaussianPath.deficit (E i) (ω i)) atTop (𝓝 0)

theorem Extract.of_selected (ha : 0 < a) (hr : Regime Gaussian.design a E)
    (hc : Small (fun i => (E i).μ) (fun i => (E i).clippedCost)) (q : ℕ → Probe)
    (hlim : ∀ (ω : ∀ i, Sample (E i)) (K : ℝ), Selected a E ω K q →
      ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
        Extracted.{0,0,0,0,0,f} (fun i s => Y (E (r i)) s (ω (r i)))
          (fun i => (E (r i)).n) F Z a) :
    Extract E F Z a := by
  obtain ⟨K,hK,hm⟩ := matrix_zero hr
  choose G hG hg using fun k => (col_small hr (q k)).events
  choose H hH hh using fun k => (row_small ha hr (q k)).events
  let D := fun k i w => clocksGood (E i) k w ∧ matrixGood (E i) K k w ∧ w ∈ G k i ∩ H k i
  refine Extract.of_outputs ha hr hc (D := D) (swings_summable (max 1 (a+1)))
    (swings_risk hr) ?_ ?_
  · intro k
    have hi := (clocks_zero hr k).add ((hm k).add (intersection (hG k) (hH k)).2)
    rw [add_zero,add_zero] at hi
    exact squeeze_zero (fun _ => risk_nonneg)
      (fun i => risk_and le_rfl (risk_and le_rfl le_rfl)) hi
  intro ω hw hd hb hs hv
  exact hlim ω K ⟨ha,hr,hK,hw,fun k => (hd k).mono fun _ h => h.1,
    fun k => (hd k).mono fun _ h => h.2.1,
    fun k => hg k ω ((hd k).mono fun _ h => h.2.2.1),
    fun k => hh k ω ((hd k).mono fun _ h => h.2.2.2),hb,hs,hv⟩

end RegularCapacity.GaussianPath
end

/-!
# Consequences of a single deterministic selection, in the order of the two limits
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open ProbabilityTheory Obstruction Matrix Spectral
open scoped Real
universe u f
variable (e : Experiment.{u}) {s t : ℝ}
open Step
variable {R B : ℝ}
open Tensor (gaussian)
open Canonical (observations)
variable {u : ℝ} {W : Sample e → ℝ}
variable {τ : ℕ → ℝ} {n : ℕ}
variable {a : ℝ} {E : ℕ → Experiment.{u}}
open Columns Remaining Projection
variable {S : Type f} [MeasurableSpace S] {μ₀ : Measure S}
variable {F : Information S} {Z : Lp ℝ 2 μ₀}
open Endpoint
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable (h : Selected a E ω K q)
include h

theorem Selected.energy (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ u ∈ Icc (0:ℝ) 1,
       |centeredSize (E i) u (ω i)| < ε := by
  obtain ⟨k,hk⟩ := (slack_zero.eventually_lt_const hε).exists
  filter_upwards [h.clocks k] with i hi
  exact fun _ hu => (size_uniform _ hi hu).trans_lt hk

theorem Selected.trace (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      |massError (E i) s t (ω i)| < ε := by
  have hh := width_zero.const_mul 4
  rw [mul_zero] at hh
  obtain ⟨k,hk⟩ := (hh.eventually_lt_const hε).exists
  filter_upwards [h.clocks k] with i hi
  exact fun _ _ hs ht hr => (interval_uniform _ hi hs ht hr).trans_lt hk

theorem Selected.mean_end : Tendsto (fun i => meanSize (E i) 1) atTop (𝓝 1) := by
  have hh : Tendsto (fun i => centeredSize (E i) 1 (ω i)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h.energy ε hε] with i hi
    rw [Real.dist_eq,sub_zero]
    exact hi 1 (right_mem_Icc.mpr zero_le_one)
  have ht := h.ends.sub hh
  rw [sub_zero] at ht
  exact ht.congr fun i => sub_sub_cancel (magnitude (E i) 1 (ω i)) (meanSize (E i) 1)

theorem Selected.trace_cap :
    ∀ᶠ i in atTop, colMass (E i) 0 1 (ω i)/(E i).n ≤ 2 := by
  filter_upwards [h.trace 1 zero_lt_one] with i hi
  have hh := (abs_lt.mp (hi 0 1 le_rfl zero_le_one le_rfl)).2
  rw [massError] at hh
  linarith only [hh,(mean_range (E i) 1).2,(mean_range (E i) 0).1]

theorem Selected.oscillation :
    Tendsto (fun r : ℕ × ℕ => meshWidth r.1 * ∑ j ∈ Finset.range (count r.1),
      combined (E r.2) (times (E r.2) r.1 j) (times (E r.2) r.1 (j+1)) (ω r.2))
      refineLimit (𝓝 0) := by
  have ht := weighted_zero.const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero' (.of_forall fun _ => mul_nonneg (width_pos _).le
    (Finset.sum_nonneg fun _ _ => combined_nonneg _ _ _ _)) ?_
    (iterated_limit (f := fun r => 2*(meshWidth r.1*swingLimit r.1))
      (.of_forall fun _ => tendsto_const_nhds) ht)
  exact eventually_curry_iff.mpr (h.sweep.mono fun _ hk =>
    hk.mono fun _ hi => integrated_oscillation _ hi)

theorem Selected.subseq {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    Selected a (E ∘ r) (fun i => ω (r i)) K q :=
  ⟨h.positive,⟨fun i => h.regime.mem (r i),h.regime.grows.comp hr,h.regime.aspect.comp hr,
    h.regime.slow.comp hr⟩,h.bound,h.sweep.mono (fun _ hk => hr.eventually hk),
    fun k => hr.eventually (h.clocks k),fun k => hr.eventually (h.design k),
    fun k => (h.column k).comp hr,fun k => (h.row k).comp hr,h.small.comp hr,h.ends.comp hr,
    h.deficit.comp hr⟩

end RegularCapacity.GaussianPath
end
