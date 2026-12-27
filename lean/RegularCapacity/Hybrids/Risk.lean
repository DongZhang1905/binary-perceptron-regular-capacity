import RegularCapacity.Hybrids.Matrix

/-!
# Comparison of violation probabilities for a fixed deterministic tape
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Hybrids

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Variation Replacement
open SmallBall (Design)
open scoped Real
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {p q k : ℕ} {σ τ : NNReal} {K B R M δ γ ε C : ℝ}
  {A : Ω → Mat p q} {G : Ω' → Mat p q}
  {α : Slot p q → Measure ℝ} [∀ i, IsProbabilityMeasure (α i)]
open Sampling Readout Probe Obstruction
variable {s : Side} {P : Code k s} {e : Tape k p q}

omit [IsProbabilityMeasure μ] in
theorem widen (h : Design μ A σ) (ht : σ ≤ τ) : Design μ A τ :=
  ⟨h.entries,fun i j => relax (h.mgf i j) ht,h.mean,h.unit⟩

structure Allows (M : ℝ) (e : Tape k p q) : Prop where
  ratio : √(p:ℝ) ≤ M*√(q:ℝ)
  inputs : ∀ s j, length (seed e s j) ≤ M*√(q:ℝ)

theorem Allows.region (he : Allows M e) {A : Mat p q} (ha : Bound A K) :
    Extension.Region K M e A := ⟨he.ratio,ha,he.inputs⟩

def passes (P : Code k s) (e : Tape k p q) (ε : ℝ) (A : Mat p q) :=
  rms q (Readout.eval e (SmallBall.scale A) P) < ε

def loss (P : Code k s) (e : Tape k p q) (δ γ : ℝ) (A : Ω → Mat p q) (ω : Ω) :=
  score P δ γ e (SmallBall.scale (A ω))

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
theorem loss_abs (P : Code k s) (δ γ : ℝ) (e : Tape k p q) (A : Ω → Mat p q) (ω : Ω) :
    |loss P e δ γ A ω| ≤ 1 := by
  have hh := score_mem P δ γ e (SmallBall.scale (A ω))
  rw [loss,abs_of_nonneg hh.1]; exact hh.2

theorem loss_int (h : Design μ A σ) (P : Code k s) (δ γ : ℝ) (e : Tape k p q) :
    Integrable (loss P e δ γ A) μ := by
  have hh : Continuous (fun a : Mat p q => score P δ γ e (SmallBall.scale a)) :=
    (score_cont _ _ _ _).comp ((continuous_id (X := Mat p q)).const_smul (√(q:ℝ))⁻¹)
  refine (integrable_const (μ := μ) (1:ℝ)).mono'
    (hh.measurable.comp h.entries.meas).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  simpa only [Real.norm_eq_abs] using loss_abs P δ γ e A ω

theorem mean_le (h : Design μ A σ) (he : Allows M e) (hq : 0 < q)
    (hc : Checks P K M ε δ γ C) (hb : risk μ (fun ω => Bound (SmallBall.scale (A ω)) K) ≤ B) :
    (∫ ω, loss P e δ γ A ω ∂μ) ≤ B + risk μ (fun ω => passes P e (ε/4) (A ω)) := by
  refine (le_abs_self _).trans ?_
  have hh := expect (loss_int h P δ γ e) zero_le_one (le_refl 0) (loss_abs _ _ _ _ _)
    (fun ω hw => (show |loss P e δ γ A ω| ≤ 0 by
      rw [loss,hc.zero (he.region hw.1) hq hw.2,abs_zero]))
    (risk_and hb (le_refl (risk μ (fun ω => passes P e (ε/4) (A ω)))))
  simpa only [one_mul,zero_add] using hh

theorem risk_le (h : Design μ A σ) (he : Allows M e) (hq : 0 < q)
    (hc : Checks P K M ε δ γ C) (hb : risk μ (fun ω => Bound (SmallBall.scale (A ω)) K) ≤ B) :
    risk μ (fun ω => passes P e ε (A ω)) ≤ B + 2*(∫ ω, loss P e δ γ A ω ∂μ) := by
  have hh := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω =>
    (score_mem P δ γ e (SmallBall.scale (A ω))).1) (loss_int h P δ γ e) (1/2)
  have ht : risk μ (fun ω => loss P e δ γ A ω < 1/2) ≤
      2*(∫ ω, loss P e δ γ A ω ∂μ) := by
    simp only [risk,not_lt,loss]
    linarith only [hh]
  refine risk_transfer (risk_and hb ht) (fun ω hw => ?_)
  by_contra hn
  have hb' := hc.half (he.region hw.1) hq (le_of_not_gt hn)
  exact (ne_of_lt hw.2) hb'

end RegularCapacity.Hybrids
end

/-!
# A quantitative comparison for any fixed circuit and bounded tape
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Hybrids

open MeasureTheory Filter Topology Set
open Matrix ProbabilityTheory Spectral Variation Replacement
open SmallBall (Design)
open scoped Real
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {p q k : ℕ} {σ τ : NNReal} {K B R M δ γ ε C : ℝ}
  {A : Ω → Mat p q} {G : Ω' → Mat p q}
  {α : Slot p q → Measure ℝ} [∀ i, IsProbabilityMeasure (α i)]
open Sampling Readout Probe Obstruction
variable {s : Side} {P : Code k s} {e : Tape k p q}

def errorBound (σ : NNReal) (B C q : ℝ) := 3*Gaussian.tail 1 q + 2*fee σ B C q

theorem error_limit (σ : NNReal) (B C : ℝ) : Tendsto (errorBound σ B C) atTop (𝓝 0) := by
  simpa only [mul_zero,add_zero] using!
    ((Gaussian.tail_limit zero_lt_one).const_mul 3).add ((fee_limit σ B C).const_mul 2)

theorem program (hσ : 0 < σ) (hA : Design μ A σ) (hG : Design ν G σ)
    (he : Allows M e) (hq : 0 < q) (hb : 1 ≤ B) (hp : (p:ℝ) ≤ B*q)
    (hr : 2 ≤ radius q) (hc : Checks P (SmallBall.bound B σ) M ε δ γ C) :
    risk μ (fun ω => passes P e ε (A ω)) ≤ errorBound σ B C q +
      2*risk ν (fun ω => passes P e (ε/4) (G ω)) := by
  have hq' : 0 < (q:ℝ) := by positivity
  have hk := hc.nonneg
  have hR : 1 ≤ radius q := by linarith
  have ht : 0 ≤ radius q := zero_le_one.trans hR
  have ha : Admits (score P δ γ e) (SmallBall.bound B σ) (radius q)
      ((2*radius q/√q)^3 * (C*q)) :=
    fun A h => hc.variation (he.region h) hq (by positivity) (step_small hr hq')
  have hh (a : Mat p q) : |score P δ γ e a| ≤ 1 := by
    have hm := score_mem P δ γ e a
    rw [abs_of_nonneg hm.1]; exact hm.2
  have hl := (compare_matrix hA hG le_rfl le_rfl hσ hq hb hp hR (by positivity)
    (score_cont P δ γ e) hh ha).trans (charge_le σ hp hq' hR C)
  have h₁ := risk_le hA he hq hc (hA.operator hσ hb hq hp)
  have h₂ := mean_le hG he hq hc (hG.operator hσ hb hq hp)
  unfold loss at h₁ h₂
  unfold errorBound
  linarith only [h₁,h₂,(abs_le.mp hl).2]

theorem both_iff (P : Code k .col) (b : ℚ) (ε : ℝ) (e : Tape k p q) (A : Mat p q) :
    good b ε P (e,fun i j => A i j) ↔
      passes (residue P) e ε A ∧ passes (short b P) e ε A :=
  measured P b ε (e,fun i j => A i j)

theorem both {P : Code k .col} {b : ℚ} {δ' γ' C' : ℝ}
    (hσ : 0 < σ) (hA : Design μ A σ) (hG : Design ν G σ)
    (he : Allows M e) (hq : 0 < q) (hb : 1 ≤ B) (hp : (p:ℝ) ≤ B*q)
    (hr : 2 ≤ radius q) (hc : Checks (residue P) (SmallBall.bound B σ) M ε δ γ C)
    (hc' : Checks (short b P) (SmallBall.bound B σ) M ε δ' γ' C') :
    risk μ (fun ω => good b ε P (e,fun i j => A ω i j)) ≤
      (errorBound σ B C q + errorBound σ B C' q) +
      4*risk ν (fun ω => good b (ε/4) P (e,fun i j => G ω i j)) := by
  simp only [both_iff]
  let Ra := fun ω => passes (residue P) e (ε/4) (G ω)
  let Rb := fun ω => passes (short b P) e (ε/4) (G ω)
  have h₁ : risk ν Ra ≤ risk ν (fun ω => Ra ω ∧ Rb ω) := risk_mono fun _ h => h.1
  have h₂ : risk ν Rb ≤ risk ν (fun ω => Ra ω ∧ Rb ω) := risk_mono fun _ h => h.2
  have ht := risk_and (program hσ hA hG he hq hb hp hr hc)
    (program hσ hA hG he hq hb hp hr hc')
  refine ht.trans ?_
  unfold Ra Rb at h₁ h₂
  linarith only [h₁,h₂]

end RegularCapacity.Hybrids
end
