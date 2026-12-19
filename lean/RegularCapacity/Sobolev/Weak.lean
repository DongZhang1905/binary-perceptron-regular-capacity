import RegularCapacity.Split.Before
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Sequential weak compactness for derivatives in Gaussian L²
-/
set_option autoImplicit false
noncomputable section
namespace RegularCapacity.Sobolev

open MeasureTheory Filter Topology Set
open Smoothing (normal energy)
open scoped Real InnerProductSpace
variable {f g : ℝ → ℝ} {a b C : ℝ}

abbrev Space := Lp ℝ 2 normal

theorem pairing (hf : MemLp f 2 normal) (hg : MemLp g 2 normal) :
    ⟪hf.toLp f,hg.toLp g⟫_ℝ = ∫ x, f x*g x ∂normal := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw [Real.inner_apply,hx,hy]

theorem squared (hf : MemLp f 2 normal) :
    ‖hf.toLp f‖^2 = energy f := by
  rw [← real_inner_self_eq_norm_sq,pairing]
  simp only [energy,sq]

theorem weak (X : ℕ → Space) (h : ∀ n, ‖X n‖^2 ≤ C) :
    ∃ (Y : Space) (k : ℕ → ℕ), StrictMono k ∧ ‖Y‖^2 ≤ C ∧
      ∀ Z : Space, Tendsto (fun n => ⟪X (k n),Z⟫_ℝ) atTop (𝓝 ⟪Y,Z⟫_ℝ) := by
  have : Fact ((2:ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let R := InnerProductSpace.toDual ℝ Space
  let u (n : ℕ) : WeakDual ℝ Space := StrongDual.toWeakDual (R (X n))
  have hp : 0 ≤ C := (sq_nonneg _).trans (h 0)
  have hu : ∀ n, u n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Space) (√C) := by
    intro n
    change R (X n) ∈ Metric.closedBall 0 (√C)
    rw [Metric.mem_closedBall,dist_zero_right,R.norm_map]
    exact (Real.le_sqrt (norm_nonneg _) hp).2 (h n)
  obtain ⟨w,hw,k,hk,ht⟩ := WeakDual.isSeqCompact_closedBall ℝ Space 0 (√C) hu
  obtain ⟨Y,hy⟩ := R.surjective (WeakDual.toStrongDual w)
  refine ⟨Y,k,hk,?_,?_⟩
  · rw [mem_preimage,← hy,Metric.mem_closedBall,dist_zero_right,R.norm_map] at hw
    exact (Real.le_sqrt (norm_nonneg _) hp).1 hw
  intro Z
  have he : w Z = ⟪Y,Z⟫_ℝ := by
    change WeakDual.toStrongDual w Z = _
    rw [← hy]; rfl
  rw [← he]
  exact ((WeakDual.eval_continuous Z).tendsto w).comp ht

theorem extract {d : ℕ → ℝ → ℝ} (hm : ∀ n, MemLp (d n) 2 normal)
    (h : ∀ n, energy (d n) ≤ C) :
    ∃ (v : ℝ → ℝ) (k : ℕ → ℕ), StrictMono k ∧ MemLp v 2 normal ∧ energy v ≤ C ∧
      ∀ w : ℝ → ℝ, MemLp w 2 normal →
        Tendsto (fun n => ∫ x, d (k n) x * w x ∂normal)
          atTop (𝓝 (∫ x, v x * w x ∂normal)) := by
  obtain ⟨Y,k,hk,hy,he⟩ := weak (fun n => (hm n).toLp (d n))
    (C := C) (fun n => (squared (hm n)).trans_le (h n))
  refine ⟨Y,k,hk,Lp.memLp Y,?_,?_⟩
  · rw [← squared (Lp.memLp Y),Lp.toLp_coeFn]
    exact hy
  intro w hw
  have ht := he (hw.toLp w)
  simp only [pairing] at ht
  rw [← pairing (Lp.memLp Y) hw,Lp.toLp_coeFn]
  exact ht

end RegularCapacity.Sobolev
end
