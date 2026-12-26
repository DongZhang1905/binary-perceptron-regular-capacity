import RegularCapacity.Columns.Functional

/-!
# Pulling the rate back through flat intervals of the variance clock
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Columns Projection LimitClock
variable {p t : ℝ → ℝ}

theorem deriv_flat {x : ℝ} {f : ℝ → ℝ} {C : NNReal} (h : HasDerivAt t 0 x)
    (hf : LipschitzWith C f) : HasDerivAt (fun y => f (t y)) 0 x := by
  rw [hasDerivAt_iff_tendsto] at h ⊢
  simp only [smul_zero,sub_zero] at h ⊢
  have he := h.const_mul (C:ℝ)
  rw [mul_zero] at he
  refine squeeze_zero (fun _ => by positivity) (fun y => ?_) he
  rw [mul_left_comm (C:ℝ)]
  have hh := hf.dist_le_mul (t y) (t x)
  rw [dist_eq_norm,dist_eq_norm] at hh
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem ae_active (h : Pair p t) {P : ℝ → Prop}
    (ha : ∀ᵐ y ∂volume.restrict (Ioc (t 0) 1), P y) :
    ∀ᵐ x ∂window, deriv t x ≠ 0 → P (t x) := by
  have hb : ∀ᵐ y ∂Measure.map t h.var.change.weighted, P y := by
    rw [h.var.change.substitute]
    exact ha
  have he := ae_of_ae_map h.var.lip.continuous.measurable.aemeasurable hb
  rw [TimeChange.weighted,ae_withDensity_iff h.var.change.measurable.ennreal_ofReal] at he
  filter_upwards [he] with x hx
  exact fun ht => hx (ENNReal.ofReal_ne_zero_iff.mpr
    (lt_of_le_of_ne h.var.mono.deriv_nonneg (Ne.symm ht)))

theorem pull_deriv (h : Pair p t) {f g : ℝ → ℝ} {C : NNReal}
    (hf : LipschitzWith C f)
    (hd : ∀ᵐ y ∂volume.restrict (Ioc (t 0) 1), HasDerivAt f (g y) y) :
    ∀ᵐ x ∂window, HasDerivAt (fun u => f (t u)) (deriv t x * g (t x)) x := by
  filter_upwards [ae_active h hd,ae_restrict_of_ae
    h.var.lip.ae_differentiableAt_real] with x hx ht
  by_cases he : deriv t x = 0
  · rw [he,zero_mul]
    exact deriv_flat (he ▸ ht.hasDerivAt) hf
  · rw [mul_comm]
    exact (hx he).comp x ht.hasDerivAt

structure Suffix (r : ℝ) (P : Path) : Prop where
  curve : Curve r P.state
  equation : Evolves P 1 r 1
  density : ∀ T : Test, ∀ᵐ x ∂volume.restrict (Ioc r 1),
      (P.rate x).eval T.dd = deriv (observable P.state T) x

theorem Suffix.pull (h : Pair p t) {P : Path} (hp : Suffix (t 0) P) (T : Test) :
    ∀ᵐ x ∂window, HasDerivAt (fun u => observable P.state T (t u))
      (deriv t x * (P.rate (t x)).eval T.dd) x := by
  obtain ⟨_,hl⟩ := hp.curve.lip T
  apply pull_deriv h (g := fun y => (P.rate y).eval T.dd) hl
  filter_upwards [hp.density T,ae_restrict_of_ae (hp.curve.derivative T)] with x hx hd
  rw [hx]
  exact hd.hasDerivAt

end RegularCapacity.GaussianPath
end

/-!
# An admissible suffix and identification of its state and instantaneous rate
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}

structure ColumnPath (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i)) (t : ℝ → ℝ)
    (P : Path) : Prop extends Suffix (t 0) P where
  state : ∀ x v, Covers v x → ∀ f, Continuous f →
    Tendsto (readCol E ω v f) refineLimit (𝓝 ((P.state (t x)).eval f))
  rate : ∀ f, Continuous f → ∀ᵐ x ∂window, ∀ v, Covers v x →
    Tendsto (cellRate E ω v (fun e w s t => columnFlow e w s t f))
      refineLimit (𝓝 (deriv t x * (P.rate (t x)).eval f))

theorem Sampled.pull_cell (h : Sampled a E ω K q p t A)
    (hs : Extends (level t) (lawAt A) P.state)
    (T : Test) {d : ℝ} (hv : Covers v x)
    (hd : HasDerivAt (fun y => observable P.state T (t y)) d x) :
    Tendsto (cellRate E ω v (fun e w s t => columnFlow e w s t T.dd))
      refineLimit (𝓝 d) := by
  apply iterated_limit _ (hv.slope hd)
  refine .of_forall fun k => ?_
  have hh := h.increment (node_mono k (Nat.le_succ (v k))) T
  have he (j : ℕ) : (A k j).eval T.f = (P.state (t (node k j))).eval T.f := hs (k,j) _ T.cont
  rw [he,he] at hh
  simp only [observable,← mul_sub]
  exact hh.div_const _

theorem Sampled.column_path (h : Sampled a E ω K q p t A) :
    ∃ P, ColumnPath E ω t P := by
  obtain ⟨M,hM,he⟩ := h.curve
  obtain ⟨P,hP,h₁,h₂⟩ := hM.path
  subst M
  have hs : Suffix (t 0) P := ⟨hM,h₁,h₂⟩
  refine ⟨P,hs,fun _ _ hv _ hf => h.read hM he hv.shrinks hf,?_⟩
  intro f hf
  filter_upwards [hs.pull h.pair (Test.twice hf)] with x hx
  exact fun _ hv => h.pull_cell he (Test.twice hf) hv hx

theorem ColumnPath.subseq (h : ColumnPath E ω t P) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    ColumnPath (E ∘ r) (fun i => ω (r i)) t P := by
  refine ⟨h.toSuffix,?_,?_⟩
  · intro x v hv f hf
    have H := (h.state x v hv f hf).comp (sub_curry hr)
    exact H
  · intro f hf
    filter_upwards [h.rate f hf] with x hx
    intro v hv
    have H := (hx v hv).comp (sub_curry hr)
    exact H

theorem ColumnPath.complete (h : ColumnPath E ω t P) :
    ∃ (Q : Path) (hh : Meets Q P.symm (t 0)), Full (join hh) := by
  have ht := h.curve.range
  obtain ⟨Q,hQ,h₀,hh⟩ := prefix_exists P (h.curve.moment _ (left_mem_Icc.mpr ht.2))
  exact ⟨Q,hh,hh.full ht hQ h₀ h.equation.symm⟩

end RegularCapacity.GaussianPath
end

/-!
# Densities for the common control problem, constructed from separate marginal data
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}
open Projection Remaining

structure RowData (p : ℝ → ℝ) where
  law : ℝ → ProbabilityMeasure ℝ
  variance : ℝ → Measure ℝ
  finite : ∀ x, IsFiniteMeasure (variance x)
  g : ℝ → ℝ → ℝ
  drift : ∀ x, MemLp (g x) 2 (law x : Measure ℝ)
  measurable : ∀ x, Measurable (g x)
  flat : ∀ x, deriv p x = 0 → g x =ᵐ[(law x : Measure ℝ)] 0

attribute [instance] RowData.finite

namespace RowData

variable (D : RowData p)
def ν (x : ℝ) := (D.law x : Measure ℝ)
instance prob (x : ℝ) : IsProbabilityMeasure (D.ν x) := (D.law x).property

def common (x : ℝ) := D.ν x + D.variance x
instance finite_common (x : ℝ) : IsFiniteMeasure (D.common x) := by
  unfold common
  infer_instance

def state (x : ℝ) := Columns.density (D.ν x) (D.common x)
def sigma (x : ℝ) := Columns.density (D.variance x) (D.common x)

theorem represents (x : ℝ) : Represents (D.ν x) (D.common x) (D.state x) :=
  Columns.left _ _

theorem flux (x : ℝ) : Represents (D.variance x) (D.common x) (D.sigma x) :=
  Columns.right _ _

variable (hp : Pair p t) (ha : 0 ≤ a) (P : Path)

def tracker (p : ℝ) := if 0 < p then p else 1

theorem reference_density (x : ℝ) :
    Density (fun y => hp.clock.Q x * D.state x y) := by
  have hq : hp.clock.Q x ≤ 1 :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,NNReal.coe_one]
      using! (norm_deriv_le_of_lipschitz (x₀ := x) hp.q_lip))
  have hd := (D.represents x).bounded
  refine ⟨measurable_const.mul hd.measurable,fun y => ?_⟩
  exact ⟨mul_nonneg (hp.clock.reference x) (hd.bounds y).1,
    (mul_le_of_le_one_left (hd.bounds y).1 hq).trans (hd.bounds y).2⟩

def rates (x : ℝ) : Rates where
  ν := D.ν x
  row := D.common x
  col := (P.state (t x)).μ + (P.rate (t x)).μ
  finiteν := by infer_instance
  finiteRow := by infer_instance
  finiteCol := by infer_instance
  g := D.g x
  r y := hp.clock.Q x * D.state x y
  s := D.sigma x
  m := Columns.density (P.state (t x)).μ ((P.state (t x)).μ + (P.rate (t x)).μ)
  k := Columns.density (P.rate (t x)).μ ((P.state (t x)).μ + (P.rate (t x)).μ)
  a := a
  p := tracker (p x)
  P := deriv p x
  T := deriv t x
  load := ha
  clock := by unfold tracker; split <;> positivity
  speed := hp.phys.mono.deriv_nonneg
  time := hp.var.mono.deriv_nonneg
  drift := D.drift x
  flat := D.flat x
  reference := D.reference_density hp x
  variance := (D.flux x).bounded
  law := (Columns.left _ _).bounded
  rate := (Columns.right _ _).bounded

theorem row (x : ℝ) :
    RowLaw (D.rates hp ha P x) (hp.clock.Q x) (D.state x) :=
  ⟨(D.represents x).bounded,hp.clock.reference x,rfl,(show (D.ν x).real univ = 1 from probReal_univ),
    (D.represents x).law,D.measurable x⟩

end RowData

end RegularCapacity.GaussianPath
end

/-!
# What the row limit must represent
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}
open Projection Remaining

structure RowReads (a : ℝ) (E : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E i))
    {p : ℝ → ℝ} (D : RowData p) : Prop where
  state : ∀ x v, Covers v x → ∀ f, Continuous f → HasCompactSupport f →
    Tendsto (readRow E ω v f) refineLimit (𝓝 (a*∫ y, f y ∂D.ν x))
  drift : ∀ l, Continuous l → HasCompactSupport l → ∀ᵐ x ∂window, 0 < p x → ∀ v, Covers v x →
    Tendsto (cellRate E ω v (fun e w s t => driftFlow e w s t l))
      refineLimit (𝓝 (a*∫ y, l y*D.g x y ∂D.ν x))
  variance : ∀ d, RowAdmissible d → ∀ᵐ x ∂window, 0 < p x → ∀ v, Covers v x →
    Tendsto (cellRate E ω v (fun e w s t => varianceFlow e w s t d))
      refineLimit (𝓝 (a*∫ y, d y ∂D.variance x))

theorem RowReads.read {D : RowData p} (h : RowReads a E ω D)
    (hp : Pair p t) (ha : 0 ≤ a) (hP : ColumnPath E ω t P) :
    Reads E ω p (D.rates hp ha P) := by
  intro l d z hl hk hd hz
  have hzi : Continuous (fun y => (z y)⁻¹) := hz.1.inv₀ fun y => (col_positive hz y).ne'
  filter_upwards [h.drift l hl hk,h.variance d hd,hP.rate _ hzi] with x h₁ h₂ h₃
  intro hx v hv
  have hw : Continuous (fun y => weight (d y)) :=
    hd.1.div (continuous_const.add hd.1) fun y => (add_pos_of_pos_of_nonneg
      zero_lt_one (hd.2.2 y)).ne'
  have hk' : HasCompactSupport (fun y => weight (d y)) :=
    hd.2.1.comp_left (g := weight) (by simp [weight])
  have hsq : HasCompactSupport (fun y => l y^2) :=
    hk.comp_left (g := fun y => y^2) (by norm_num)
  have hc := hP.state x v hv z hz.1
  have hc' := h₃ v hv
  have hb := h₂ hx v hv
  rw [(D.flux x).integral d] at hb
  rw [Law.eval,(Columns.left (P.state (t x)).μ (P.rate (t x)).μ).integral z] at hc
  rw [Law.eval,(Columns.right (P.state (t x)).μ (P.rate (t x)).μ).integral] at hc'
  refine ⟨h.state x v hv _ (hl.pow 2) hsq,h.state x v hv _ hw hk',hc,h₁ hx v hv,hb,?_⟩
  simp only [div_eq_inv_mul]
  exact hc'

end RegularCapacity.GaussianPath
end

/-!
# The common spectral budget from row limits, with no column hypotheses remaining
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.GaussianPath

open MeasureTheory Filter Topology Set
open Obstruction LimitClock
universe u
variable {a : ℝ} {E : ℕ → Experiment.{u}}
variable {ω : ∀ i, Sample (E i)} {K : ℝ} {q : ℕ → Probe}
variable {p t : ℝ → ℝ}
open Spectral Endpoint
variable {v : ℕ → ℕ} {x : ℝ}
open Columns
variable {A : ℕ → ℕ → Law}
variable {P : Path}
open Projection Remaining

theorem ColumnPath.limit (h : ColumnPath E ω t P) (D : RowData p)
    (hp : Pair p t) (ha : 0 ≤ a) :
    ∃ L : Limit window a, L.C = hp.clock ∧ L.R = D.rates hp ha P ∧
      L.state = D.state ∧ L.raw = P := by
  have ht := h.curve.range
  obtain ⟨Q,hQ,h₀,hh⟩ := prefix_exists P (h.curve.moment _ (left_mem_Icc.mpr ht.2))
  refine ⟨⟨hp.clock,hp.var.change,D.rates hp ha P,D.state,hp.zero,P,Q,h.equation,
    hQ,h₀,hh,?_⟩,rfl,rfl,rfl,rfl⟩
  refine .of_forall fun x hx => ?_
  rw [hp.physical] at hx
  refine ⟨D.row hp ha P x,rfl,?_,rfl,rfl,Columns.left _ _,Columns.right _ _⟩
  change RowData.tracker (p x) = hp.clock.p x
  rw [hp.physical,RowData.tracker,ite_eq_left hx]

theorem RowReads.budget {D : RowData p} (h : RowReads a E ω D)
    (hp : Prepared a E ω K q p t) (hP : ColumnPath E ω t P) :
    ∃ L : Limit window a, L.C = hp.pair.clock ∧
      L.R = D.rates hp.pair hp.positive.le P ∧ L.state = D.state ∧ L.raw = P ∧
        L.link.Joint := by
  obtain ⟨L,hc,hr,hs,he⟩ := hP.limit D hp.pair hp.positive.le
  refine ⟨L,hc,hr,hs,he,hp.joint_rates hc ?_⟩
  rw [hr]
  exact h.read hp.pair hp.positive.le hP

theorem Sampled.completes_columns (h : Sampled a E ω K q p t A) :
    ∃ P, ColumnPath E ω t P ∧
      ∀ D : RowData p, RowReads a E ω D →
      ∃ L : Limit window a, L.C = h.pair.clock ∧
        L.R = D.rates h.pair h.positive.le P ∧ L.state = D.state ∧ L.raw = P ∧ L.link.Joint := by
  obtain ⟨P,hP⟩ := h.column_path
  exact ⟨P,hP,fun _ hr => hr.budget h.toPrepared hP⟩

theorem with_columns (ha : 0 < a) (hr : Regime Gaussian.design a E)
    (hc : Small (fun i => (E i).μ) (fun i => (E i).clippedCost)) (hq : ProbesCols q) :
    ∃ (E' : ℕ → Experiment.{u}) (ω : ∀ i, Sample (E' i)) (K : ℝ) (p t : ℝ → ℝ) (P : Path),
      Prepared a E' ω K q p t ∧ ColumnPath E' ω t P := by
  obtain ⟨E',ω,K,p,t,h⟩ := prepare ha hr hc q
  obtain ⟨r,A,_,hs⟩ := h.sample hq
  obtain ⟨P,hP⟩ := hs.column_path
  exact ⟨_,_,K,p,t,P,hs.toPrepared,hP⟩

end RegularCapacity.GaussianPath
end
